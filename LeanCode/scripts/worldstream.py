#!/usr/bin/env python3
"""Run the pinned Lean project on the private Worldstream build mirror."""

import argparse
import os
from pathlib import Path
import shlex
import subprocess
import tempfile
from contextlib import contextmanager

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "LeanCode"
HOST = "worldstream"
DEST = "/home/lukas/L2C-Lean-Astra-V2"
SSH = ["ssh", "-T", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
       "-o", "ConnectTimeout=15", "-o", "ServerAliveInterval=30", "-o", "ServerAliveCountMax=5"]
GUARD = (f"cd {shlex.quote(DEST)} && test ! -e .git && "
         'test "$(cat .l2c-worldstream)" = "L2-Curvature-Conjecture build mirror v1"')
ENV = 'export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=12'
INPUTS = ["review/order.tsv", "LeanCode/Curvature.lean", "LeanCode/lean-toolchain",
          "LeanCode/lake-manifest.json", "LeanCode/lakefile.toml", "LeanCode/ledger.tsv",
          "LeanCode/verified.tsv", "LeanCode/scripts/Dependencies.lean", "LeanCode/scripts/check.py"]
REPORT = LEAN / "verified.tsv"


def remote(cmd, **kwargs):
    return subprocess.run([*SSH, HOST, f"{GUARD} && (cd LeanCode && {ENV} && {cmd})"],
                          stdin=subprocess.DEVNULL, check=True, **kwargs)


@contextmanager
def locked():
    # Keep one remote lock through upload, compilation, checks and report download.
    cmd = f"{GUARD} && exec flock -x .l2c-build.lock sh -c 'echo ready && cat >/dev/null'"
    with subprocess.Popen([*SSH, HOST, cmd], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as lock:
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


def upload():
    # The final exclusion protects everything outside these inputs from deletion.
    # In particular no .git, dependency or build cache is sent in either direction.
    patterns = ["LeanCode/", "review/", "LeanCode/scripts/", *INPUTS,
                "LeanCode/Curvature/", "LeanCode/Curvature/**/", "LeanCode/Curvature/**.lean",
                "LeanCode/.lake/", "LeanCode/.lake/scratch/", "LeanCode/.lake/scratch/**/",
                "LeanCode/.lake/scratch/**.lean"]
    subprocess.run(["rsync", "-rtc", "--delete-delay", "--omit-dir-times",
                    "-e", shlex.join(SSH), *("--include=/" + p for p in patterns),
                    "--exclude=*", "./", f"{HOST}:{DEST}/"], cwd=ROOT, check=True)


def record(data):
    if not data.startswith(b"order\tlabel\tmodule\tdeclaration\tlinked_declarations\n"):
        raise SystemExit("Invalid report header. The local report was left unchanged.")
    if REPORT.read_bytes() != data:
        with tempfile.TemporaryDirectory(dir=LEAN) as temp:
            path = Path(temp) / REPORT.name
            path.write_bytes(data)
            os.replace(path, REPORT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["status", "sync", "build", "lean", "replay", "check"])
    parser.add_argument("args", nargs=argparse.REMAINDER)
    opts = parser.parse_args()
    if opts.action in {"sync", "status"} and opts.args:
        parser.error(f"{opts.action} takes no arguments.")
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
    with locked():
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
