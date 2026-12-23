#!/usr/bin/env python3
"""Build the formalization, replay the project modules and verify the TeX ledger."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PIN = "520045ab14e26149ee970e2e617ca04b09bde5d6"
TOOLCHAIN = "leanprover/lean4:v4.32.1"
LEDGER = ROOT / "ledger.tsv"
REPORT = ROOT / "verified.tsv"
REPLAY_CACHE = ROOT / ".lake/build/curvature-replay.json"
# The statement for readers and the same file with proofs from the library.
SHOWCASE = ["Showcase", "Showcase_WithProofs"]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def output(*args):
    result = subprocess.run(args, text=True, cwd=ROOT, stdout=subprocess.PIPE, check=True)
    return result.stdout


def rows(path):
    with path.open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def check_pins():
    require((ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN, "Unexpected toolchain")
    require("version 4.32.1," in output("lean", "--version"), "Wrong active Lean version")
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    require(any(p["name"] == "mathlib" and p["rev"] == PIN and p["inputRev"] == PIN
                for p in packages), "Unexpected mathlib pin")
    for p in packages:
        path = ROOT / ".lake/packages" / p["name"]
        require(output("git", "-C", path, "rev-parse", "HEAD").strip() == p["rev"],
                f"Wrong revision in {path}")
        require(not output("git", "-C", path, "status", "--short", "--untracked-files=no"),
                f"Modified tracked dependency in {path}")


def dependencies():
    modules = set()
    declarations = {}
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake/build") as temp:
        path = Path(temp) / "dependencies.tsv"
        subprocess.run(["lake", "env", "lean", "scripts/Dependencies.lean"], check=True,
                       cwd=ROOT, env={**os.environ, "CURVATURE_DEPENDENCIES": str(path)})
        with path.open(encoding="utf-8") as lines:
            for line in lines:
                tag, body = line.rstrip("\n").split("\t", 1)
                if tag == "module":
                    modules.add(body)
                else:
                    require(tag == "decl", f"Unexpected dependency row: {tag}")
                    # Generated equation lemmas can recur in several modules.
                    # Keep the last occurrence in the deterministic import order.
                    decl = json.loads(body)
                    declarations[decl["name"]] = decl
    require("Curvature" in modules and declarations, "No project declarations found")
    return modules, declarations


def replay_inputs(modules):
    """Include actual olean parts and Lake's source and transitive import fingerprint."""
    base = ROOT / ".lake/build/lib/lean"
    seed = hashlib.sha256()
    for path in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                 "scripts/check.py", "scripts/Dependencies.lean", "scripts/Compare.lean"):
        seed.update((ROOT / path).read_bytes())
    keys = {}
    for mod in modules:
        stem = base.joinpath(*mod.split("."))
        digest = seed.copy()
        trace = json.loads(stem.with_suffix(".trace").read_text())
        digest.update(trace["depHash"].encode())
        for suffix in (".olean", ".olean.server", ".olean.private"):
            part = stem.with_suffix(suffix)
            if suffix == ".olean" or part.exists():
                digest.update(suffix.encode())
                digest.update(hashlib.sha256(part.read_bytes()).digest())
        keys[mod] = digest.hexdigest()
    return keys


def covered(targets, modules):
    """Every prefix passed to leanchecker also checks its submodules."""
    return {m for m in modules if any(m == t or m.startswith(t + ".") for t in targets)}


def replay_targets(keys, decls):
    """The prefixes of all modules that changed since the last successful replay."""
    try:
        old = json.loads(REPLAY_CACHE.read_text())
    except (FileNotFoundError, json.JSONDecodeError):
        return ["Curvature", *SHOWCASE]
    if not isinstance(old, dict):
        return ["Curvature", *SHOWCASE]
    # An import-only umbrella contains no kernel declarations to replay.
    nonempty = {d["module"] for d in decls.values()} | set(SHOWCASE)
    changed = {m for m in nonempty if old.get(m) != keys[m]}
    return sorted(m for m in changed
                  if not any(m.startswith(parent + ".") for parent in changed))


def run_checkers(targets, modules):
    """Check the targets in parallel processes and return the modules that the kernel accepted.

    Each process has a single thread. Threads of one process need private copies of all
    imports, since a compiled file can be mapped only once at its fixed address.
    """
    jobs = int(os.environ.get("CURVATURE_REPLAY_JOBS") or max(1, (os.cpu_count() or 1) * 3 // 4))
    size = Counter(".".join(parts[:i]) for parts in (m.split(".") for m in modules)
                   for i in range(1, len(parts) + 1))
    limit = sum(size[t] for t in targets) // (4 * jobs) + 1
    parts, pending = [], list(targets)
    while pending:  # Divide the large directories.
        target = pending.pop()
        if target in modules or size[target] <= limit:
            parts.append(target)
        else:
            depth = target.count(".") + 2
            pending += {".".join(m.split(".")[:depth]) for m in modules if m.startswith(target + ".")}
    groups = [[0, []] for _ in range(jobs)]
    for target in sorted(parts, key=lambda t: (-size[t], t)):
        smallest = min(groups)
        smallest[0] += size[target]
        smallest[1].append(target)
    env = dict(line.split("=", 1) for line in output("lake", "env", "env", "-0").split("\0") if line)

    def run(group):
        return subprocess.run(["leanchecker", "--verbose", *group], cwd=ROOT, check=True, text=True,
                              env={**env, "LEAN_NUM_THREADS": "1"}, stdout=subprocess.PIPE).stdout

    with ThreadPoolExecutor(jobs) as pool:
        logs = pool.map(run, [group for _, group in groups if group])
        return [m for log in logs for m in re.findall(r"^replaying (\S+)$", log, re.M)]


def compare(axioms):
    """Compare both showcase files constant by constant. A replay also collects the axioms."""
    env = {k: v for k, v in os.environ.items() if k != "CURVATURE_AXIOMS"}
    subprocess.run(["lake", "env", "lean", "scripts/Compare.lean"], cwd=ROOT, check=True,
                   env={**env, "CURVATURE_AXIOMS": "1"} if axioms else env)


def replay(modules, decls, incremental):
    modules = modules | set(SHOWCASE)
    base = ROOT / ".lake/build/lib/lean"
    stale = {".".join(p.relative_to(base).with_suffix("").parts) for p in base.rglob("*.olean")} - modules
    require(not stale, f"Remove the compiled files of modules without sources: {sorted(stale)}")
    before = replay_inputs(modules)
    targets = replay_targets(before, decls) if incremental else ["Curvature", *SHOWCASE]
    # The root only imports the other modules.
    require(all(d["module"] != "Curvature" for d in decls.values()), "Unexpected declaration in Curvature.lean")
    expected = covered(targets, modules) - {"Curvature"}
    accepted = run_checkers(targets, modules - {"Curvature"})
    require(sorted(accepted) == sorted(expected), "The replay did not check every module once")
    require(before == replay_inputs(modules), "Project artifacts changed during replay. Run again.")
    tmp = REPLAY_CACHE.with_suffix(f".{os.getpid()}.tmp")
    tmp.write_text(json.dumps(before, sort_keys=True))
    tmp.replace(REPLAY_CACHE)
    return len(expected), len(modules - {"Curvature"})


def links(name, decls, anchors):
    """Stop at the next ledger entry on each path through unlabelled helpers."""
    pending, seen, found = [name], set(), set()
    while pending:
        n = pending.pop()
        if n in seen:
            continue
        seen.add(n)
        require(n in decls, f"Missing project dependency {n}")
        if n != name and n in anchors:
            found.add(n)
        else:
            pending.extend(decls[n]["dependencies"])
    return sorted(found)


def summary(ledger):
    counts = Counter(r["status"] for r in ledger)
    complete = counts["verified"]
    print(f"Blueprint coverage {complete}/{len(ledger)} ({complete / len(ledger):.2%}), "
          f"{counts['partial']} partial, {counts['open']} open")
    pending = next((r for r in ledger if r["status"] != "verified"), None)
    if pending:
        print(f"First unfinished entry {pending['order']} {pending['label']} — {pending['remaining']}")


def check_ledger(decls, record):
    schedule = rows(ROOT.parent / "review/order.tsv")
    ledger = rows(LEDGER)
    require([(r["order"], r["label"]) for r in ledger] ==
            [(r["order"], r["label"]) for r in schedule],
            "Ledger must contain each scheduled label exactly once in order")
    anchors = {name for row in ledger for name in row["declarations"].split()}
    missing = [f'{row["label"]}: {name}' for row in ledger
               for name in row["declarations"].split() if name not in decls]
    require(not missing, "Missing from the built project:\n" + "\n".join(missing))
    report = io.StringIO()
    write = csv.writer(report, delimiter="\t", lineterminator="\n").writerow
    write(["order", "label", "module", "declaration", "linked_declarations"])
    for entry, tex in zip(ledger, schedule):
        label = entry["label"]
        status = entry["status"]
        names = entry["declarations"].split()
        require(status in ("open", "partial", "verified"), f"{label}: bad status")
        require(bool(names) == (status != "open"), f"{label}: missing or spurious declarations")
        require(bool(entry["remaining"].strip("-")) == (status != "verified"), f"{label}: check obligations")
        for name in names:
            decl = decls[name]
            write([entry["order"], label, decl["module"], name,
                   " ".join(links(name, decls, anchors)) or "-"])
        if status == "verified" and tex["kind"] not in ("definition", "remark"):
            require(any(decls[n]["theorem"] for n in names), f"{label}: missing theorem")
    if record:
        REPORT.write_text(report.getvalue(), encoding="utf-8")
    else:
        require(REPORT.read_text(encoding="utf-8") == report.getvalue(),
                "Dependency report changed. Review the ledger and rerun with --record")
    summary(ledger)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", action="store_true",
                        help="build the entire root and record dependencies without a second kernel replay")
    parser.add_argument("--record", action="store_true", help="regenerate verified.tsv during replay")
    parser.add_argument("--imports-only", action="store_true",
                        help="while drafting, allow extra sources outside the import graph")
    parser.add_argument("--incremental", action="store_true",
                        help="reuse successful kernel replays for unchanged local build artifacts")
    parser.add_argument("--summary", action="store_true", help="show ledger counts without checking")
    args = parser.parse_args()
    if args.checkpoint and (args.record or args.imports_only or args.incremental or args.summary):
        parser.error("--checkpoint is a standalone integrated build and report")
    if args.summary:
        summary(rows(LEDGER))
        return
    subprocess.run(["lake", "build", "Curvature", *SHOWCASE], check=True, cwd=ROOT)
    check_pins()
    modules, decls = dependencies()
    sources = {"Curvature"} | {".".join(p.relative_to(ROOT).with_suffix("").parts)
                              for p in (ROOT / "Curvature").rglob("*.lean")}
    require(not (modules - sources), f"Missing sources for {modules - sources}")
    if not args.imports_only:
        require(modules == sources, f"Outside Curvature.lean imports: {sources - modules}")
    compare(axioms=not args.checkpoint)
    if args.checkpoint:
        print(f"Built {len(modules)} modules and indexed {len(decls)} declarations (no replay)")
    else:
        count, total = replay(modules, decls, args.incremental)
        print(f"Replayed {count}/{total} modules and indexed {len(decls)} declarations")
    check_ledger(decls, args.record or args.checkpoint)
    details = ROOT / ".lake/build/curvature-dependencies.json"
    details.write_text(json.dumps(decls, ensure_ascii=False, sort_keys=True), encoding="utf-8")


if __name__ == "__main__":
    main()
