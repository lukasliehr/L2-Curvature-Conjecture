#!/usr/bin/env python3
"""Run the pinned Lean project on the private Worldstream build mirror."""

import argparse
import fcntl
import json
import os
from pathlib import Path
import re
import shlex
import stat
import statistics
import subprocess
import sys
import tempfile
import time
from collections import deque
from contextlib import contextmanager, nullcontext

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "LeanCode"
HOST = "worldstream"
DEST = "/home/lukas/L2C-Lean-Astra-V2"
SSH = ["ssh", "-T", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
       "-o", "ConnectTimeout=15", "-o", "ServerAliveInterval=30", "-o", "ServerAliveCountMax=5"]
GUARD = (f"cd {shlex.quote(DEST)} && test ! -e .git && "
         'test "$(cat .l2c-worldstream)" = "L2-Curvature-Conjecture build mirror v1"')
ENV = 'export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=12 CURVATURE_REPLAY_JOBS="$(nproc)"'
BUILD_INPUTS = ["LeanCode/Curvature.lean", "LeanCode/lean-toolchain",
                "LeanCode/lake-manifest.json", "LeanCode/lakefile.toml"]
INPUTS = [*BUILD_INPUTS, "review/order.tsv", "LeanCode/ledger.tsv",
          "LeanCode/verified.tsv", "LeanCode/scripts/Dependencies.lean", "LeanCode/scripts/check.py",
          "LeanCode/scripts/Compare.lean", "LeanCode/Showcase.lean", "LeanCode/Showcase_WithProofs.lean"]
REPORT = LEAN / "verified.tsv"
QUEUE = LEAN / ".lake/worldstream-builds"
TIMINGS = QUEUE / "timings.jsonl"


def ssh_options():
    """Share only the transport. Each invocation still acquires its own remote flock."""
    if os.environ.get("L2C_SSH_REUSE") == "0":
        return SSH
    directory = LEAN / ".lake/ws-ssh"
    # OpenSSH also appends a random suffix while binding the control socket.
    if len(os.fsencode(directory / HOST)) > 88 or "%" in str(directory):
        return SSH
    try:
        directory.mkdir(mode=0o700, parents=True, exist_ok=True)
        info = directory.lstat()
    except OSError:
        return SSH
    if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o077:
        return SSH
    return [*SSH, "-o", "ControlMaster=auto", "-o", "ControlPersist=60",
            "-o", f"ControlPath={directory}/%n"]


@contextmanager
def checkpoint_slot():
    """Reject a duplicate submission, including while the first is waiting for the builder."""
    QUEUE.mkdir(mode=0o700, parents=True, exist_ok=True)
    with (QUEUE / "checkpoint.lock").open("a") as slot:
        try:
            fcntl.flock(slot, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("A checkpoint is already in progress. Collect its result. "
                             "This request did not run.") from None
        yield


def remote(cmd, **kwargs):
    return subprocess.run([*ssh_options(), HOST, f"{GUARD} && (cd LeanCode && {ENV} && {cmd})"],
                          stdin=subprocess.DEVNULL, check=True, **kwargs)


@contextmanager
def locked():
    # Keep one remote lock through upload, compilation, checks and report download.
    cmd = f"{GUARD} && exec flock -x .l2c-build.lock sh -c 'echo ready && cat >/dev/null'"
    with subprocess.Popen([*ssh_options(), HOST, cmd], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as lock:
        if lock.stdout.readline() != b"ready\n":
            raise SystemExit("Cannot lock the dedicated Worldstream mirror. Check SSH and its marker.")
        try:
            yield
        finally:
            lock.stdin.close()
            if lock.wait() != 0:
                raise SystemExit("Lost the Worldstream lock. Retry before using the results.")


def snapshot():
    paths = [ROOT / f for f in INPUTS]
    paths.extend((LEAN / "Curvature").rglob("*.lean"))
    state = {}
    for path in paths:
        if path.is_symlink() or not path.is_file():
            raise SystemExit(f"Missing or non-regular input: {path}")
        st = path.stat()
        state[path] = (st.st_size, st.st_mtime_ns, st.st_ino)
    return state


def upload(*, modules_only=False):
    # The final exclusion protects everything outside these inputs from deletion.
    # In particular no .git, dependency or build cache is sent in either direction.
    patterns = ["LeanCode/", "LeanCode/Curvature/", "LeanCode/Curvature/**/",
                "LeanCode/Curvature/**.lean"]
    if modules_only:
        patterns.extend(BUILD_INPUTS)
    else:
        patterns.extend(["review/", "LeanCode/scripts/", *INPUTS,
                         "LeanCode/.lake/", "LeanCode/.lake/scratch/", "LeanCode/.lake/scratch/**/",
                         "LeanCode/.lake/scratch/**.lean"])
    subprocess.run(["rsync", "-rtc", "--no-inc-recursive", "--delete-delay", "--omit-dir-times",
                    "-e", shlex.join(ssh_options()), *("--include=/" + p for p in patterns),
                    "--exclude=*", "./", f"{HOST}:{DEST}/"], cwd=ROOT, check=True)


def record(data):
    if not data.startswith(b"order\tlabel\tmodule\tdeclaration\tlinked_declarations\n"):
        raise SystemExit("Invalid report header. The local report was left unchanged.")
    if REPORT.read_bytes() != data:
        with tempfile.TemporaryDirectory(dir=LEAN) as temp:
            path = Path(temp) / REPORT.name
            path.write_bytes(data)
            os.replace(path, REPORT)


def module_targets(args):
    return bool(args) and all(re.fullmatch(r"Curvature(?:\.\w+)+", arg) for arg in args)


def pending_builds(queue):
    """Include only active callers which published their targets before this upload."""
    for path in sorted(queue.glob("job-*/targets")):
        if (path.parent / "result").exists():
            continue
        try:
            with path.open() as request:
                try:
                    fcntl.flock(request, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    args = request.read().splitlines()
                    if module_targets(args):
                        yield path.parent, args
        except FileNotFoundError:
            pass  # Caller cancelled or already received an earlier batch's result.


def blocked_targets(targets, failed):
    """Classify failed imports without asking Lake to rebuild them for each caller."""
    blocked = set(failed)
    if not blocked:
        return blocked
    seen = set()
    pattern = re.compile(r"^(?:public\s+)?import\s+(Curvature(?:\.\w+)+)\b", re.M)

    def depends(module):
        if module in blocked:
            return True
        if module in seen:
            return False
        seen.add(module)
        path = LEAN.joinpath(*module.split(".")).with_suffix(".lean")
        try:
            imports = pattern.findall(path.read_text())
        except (OSError, UnicodeError):
            return False
        if any(depends(supplier) for supplier in imports):
            blocked.add(module)
            return True
        return False

    return {target for target in targets if depends(target)}


def build_group(jobs):
    """Only a successful Lake exit can establish success for any request."""
    args = list(dict.fromkeys(arg for targets in jobs.values() for arg in targets))
    cmd = shlex.join(["lake", "build", *args])
    heading = f"{HOST}:{DEST}/LeanCode$ {cmd}\n".encode()
    try:
        response = remote(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return dict.fromkeys(jobs, (0, heading + response.stdout))
    except subprocess.CalledProcessError as error:
        failure = (error.returncode, heading + error.stdout)
        if len(jobs) == 1 or error.returncode != 1:
            return dict.fromkeys(jobs, failure)
        # Lake lists failed targets at the end. Isolate those requests and
        # obtain an independent exit code for the rest using the same upload.
        failed = {line[2:].decode(errors="replace") for line in error.stdout.splitlines()
                  if line.startswith(b"- Curvature.")}
        blocked = blocked_targets(args, failed)
        results = {job: failure for job, targets in jobs.items() if blocked.intersection(targets)}
        if not results:  # Unfamiliar diagnostic. Ask Lake for each status.
            return {job: build_group({job: targets})[job] for job, targets in jobs.items()}
        remaining = {job: targets for job, targets in jobs.items() if job not in results}
        if remaining:
            results.update(build_group(remaining))
        return results


def log_batch(jobs, results, start, acquired, synced, finished):
    """Keep local timings only. Never use measurements to infer a build result."""
    outputs = {id(data): data for _, data in results.values()}
    slow = {}
    for data in outputs.values():
        for name, value, unit in re.findall(
                rb"(?:Built|Building) (Curvature\.\S+) \((\d+(?:\.\d+)?)(ms|s)\)", data):
            module = name.decode(errors="replace")
            seconds = float(value) / (1000 if unit == b"ms" else 1)
            slow[module] = max(slow.get(module, 0), seconds)
    row = dict(time=int(time.time()), requests=len(jobs), failed=sum(bool(r) for r, _ in results.values()),
               wait=round(acquired - start, 3), sync=round(synced - acquired, 3),
               lake=round(finished - synced, 3), modules=slow)
    try:
        with TIMINGS.open("a", encoding="utf-8") as log:
            print(json.dumps(row), file=log)
    except OSError as exc:
        print(f"Cannot log Worldstream timings: {exc}", file=sys.stderr)


def timings():
    if not TIMINGS.is_file():
        print("No named builds recorded yet.")
        return
    rows = deque(maxlen=100)
    with TIMINGS.open(encoding="utf-8") as log:
        for line in log:
            try:
                rows.append(json.loads(line))
            except json.JSONDecodeError:
                continue  # An interrupted or still-being-written line.
    if not rows:
        return
    print(f"Last {len(rows)} batches, {sum(r['requests'] for r in rows)} requests, "
          f"{sum(r['failed'] for r in rows)} failed requests")
    for key, label in [('wait', 'Leader queue and lock'), ('sync', 'Snapshot and sync'),
                       ('lake', 'Lake including retries')]:
        values = [r[key] for r in rows]
        print(f"{label:24} median {statistics.median(values):6.2f}s  max {max(values):6.2f}s")
    slow = {}
    for row in rows:
        for module, seconds in row["modules"].items():
            slow[module] = max(slow.get(module, 0), float(seconds))
    for module in sorted(slow, key=slow.get, reverse=True)[:10]:
        print(f"{slow[module]:7.1f}s  {module}")


def queued_build(args):
    """Share one sync and one Lake process among waiting module builds."""
    start = time.monotonic()
    queue = QUEUE
    queue.mkdir(mode=0o700, parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=queue, prefix="job-") as directory:
        job = Path(directory)
        with (job / "new").open("w") as request, (queue / "lock").open("a") as gate:
            fcntl.flock(request, fcntl.LOCK_EX)
            request.write("\n".join(args))
            request.flush()
            os.replace(job / "new", job / "targets")
            fcntl.flock(gate, fcntl.LOCK_EX)
            if not (job / "result").exists():
                with locked():
                    acquired = time.monotonic()
                    jobs = dict(pending_builds(queue))
                    jobs[job] = args
                    snapshot()
                    upload(modules_only=True)
                    synced = time.monotonic()
                    results = build_group(jobs)
                    finished = time.monotonic()
                log_batch(jobs, results, start, acquired, synced, finished)
                for dest, (status, data) in results.items():
                    try:
                        (dest / "output").write_bytes(data)
                        (dest / "result").write_text(str(status))
                    except FileNotFoundError:
                        if dest == job:
                            raise
            fcntl.flock(gate, fcntl.LOCK_UN)
            sys.stdout.buffer.write((job / "output").read_bytes())
            raise SystemExit(int((job / "result").read_text()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["status", "timings", "sync", "build", "lean", "replay", "check"])
    parser.add_argument("args", nargs=argparse.REMAINDER)
    opts = parser.parse_args()
    if opts.action in {"sync", "status", "timings"} and opts.args:
        parser.error(f"{opts.action} takes no arguments.")
    if opts.action == "timings":
        timings()
        return
    role = subprocess.run(["git", "config", "--local", "--bool", "l2c.worldstream"],
                          cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if role.stdout.strip() != "true":
        parser.error("Use the configured editing checkout. See LeanCode/WORLDSTREAM.md.")
    if opts.action == "status":
        remote("hostname && pwd && lean --version && git -C .lake/packages/mathlib rev-parse HEAD")
        return
    commands = {"build": ["lake", "build"], "lean": ["lake", "env", "lean"],
                "replay": ["lake", "env", "leanchecker"], "check": ["python3", "-u", "scripts/check.py"]}
    if opts.action == "check":
        allowed = {"--checkpoint", "--record", "--incremental", "--summary"}
        if not set(opts.args) <= allowed or ("--summary" in opts.args and len(opts.args) != 1):
            parser.error("Use check [--record] [--incremental] or check --summary.")
    print("Waiting for the Worldstream build lock...", flush=True)
    if opts.action == "build" and module_targets(opts.args):
        queued_build(opts.args)
    checkpoint = opts.action == "check" and opts.args == ["--checkpoint"]
    with (checkpoint_slot() if checkpoint else nullcontext()), locked():
        before = snapshot()
        upload()
        if opts.action == "sync":
            return
        cmd = shlex.join(commands[opts.action] + opts.args)
        print(f"{HOST}:{DEST}/LeanCode$ {cmd}", flush=True)
        if opts.action == "lean":
            # Scratch modules may import each other. Keep this search path out
            # of every project build, kernel replay and dependency scan.
            cmd = 'LEAN_PATH="$PWD/.lake/scratch" ' + cmd
        remote(cmd)
        if opts.action == "check":
            data = None
            if "--record" in opts.args or "--checkpoint" in opts.args:
                data = remote("cat verified.tsv", stdout=subprocess.PIPE).stdout
            if before != snapshot():
                raise SystemExit("Inputs changed during verification. Run the check again.")
            if data is not None:
                record(data)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as e:
        raise SystemExit(e.returncode)
