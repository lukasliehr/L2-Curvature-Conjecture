#!/usr/bin/env python3
"""Check the formal proof of the bounded L² curvature theorem.

The script builds the library and both showcase files, compares the two showcase files,
collects the axioms of both theorems, checks that every statement of the blueprint has
Lean declarations, and finally lets the kernel check every module again.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PIN = "520045ab14e26149ee970e2e617ca04b09bde5d6"
TOOLCHAIN = "leanprover/lean4:v4.32.1"
LEDGER = ROOT / "ledger.tsv"
BLUEPRINT = ROOT.parent / "Blueprint"
STATEMENT = re.compile(r"^[^%\n]*?\\begin\{(?P<kind>theorem|proposition|lemma|corollary|definition|remark|claim)\}"
                       r".*?\\label\{(?P<label>[^}]+)\}", re.M | re.S)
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
        return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))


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


def declarations():
    """All modules of the library, and for each declaration its module and whether it is a theorem."""
    modules, decls = set(), {}
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake/build") as temp:
        path = Path(temp) / "declarations.tsv"
        subprocess.run(["lake", "env", "lean", "scripts/Declarations.lean"], check=True, cwd=ROOT,
                       env={**os.environ, "CURVATURE_DECLARATIONS": str(path)})
        with path.open(encoding="utf-8") as lines:
            for line in lines:
                tag, module, *name = line.rstrip("\n").split("\t")
                if tag == "module":
                    modules.add(module)
                else:
                    # Generated lemmas can occur in several modules. The last one counts.
                    decls[name[0]] = {"module": module, "theorem": tag == "theorem"}
    require("Curvature" in modules and decls, "No project declarations found")
    return modules, decls


def replay_inputs(modules):
    """Include actual olean parts and Lake's source and transitive import fingerprint."""
    base = ROOT / ".lake/build/lib/lean"
    seed = hashlib.sha256()
    for path in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                 "scripts/check.py", "scripts/Declarations.lean", "scripts/Compare.lean"):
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
    env = json.loads(output("lake", "env", sys.executable, "-c",
                            "import json, os; print(json.dumps(dict(os.environ)))"))

    def run(group):
        return subprocess.run(["leanchecker", "--verbose", *group], cwd=ROOT, check=True, text=True,
                              env={**env, "LEAN_NUM_THREADS": "1"}, stdout=subprocess.PIPE).stdout

    with ThreadPoolExecutor(jobs) as pool:
        logs = pool.map(run, [group for _, group in groups if group])
        return [m for log in logs for m in re.findall(r"^replaying (\S+)$", log, re.M)]


def compare():
    """Compare both showcase files constant by constant and collect the axioms of both theorems."""
    require((ROOT.parent / "Showcase.lean").read_bytes() == (ROOT / "Showcase.lean").read_bytes(),
            "The two copies of Showcase.lean differ")
    subprocess.run(["lake", "env", "lean", "scripts/Compare.lean"], cwd=ROOT, check=True)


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


def check_ledger(decls):
    """Every statement of the blueprint has a row, and every row names declarations of the library."""
    ledger = rows(LEDGER)
    stated = {}
    for path in sorted(BLUEPRINT.glob("part*.tex")):
        text = path.read_text(encoding="utf-8")
        for m in STATEMENT.finditer(text):
            require(m["label"] not in stated, f"Duplicate label {m['label']}")
            stated[m["label"]] = (m["kind"], path.name, str(text.count("\n", 0, m.start("kind")) + 1))
    require([r["order"] for r in ledger] == [str(i) for i in range(1, len(ledger) + 1)], "Bad row numbers")
    require(len(ledger) == len(stated) and stated ==
            {r["label"]: (r["kind"], r["file"], r["first"]) for r in ledger},
            "The ledger does not match the statements of the blueprint")
    for r in ledger:
        names = r["declarations"].split()
        missing = [n for n in names if n not in decls]
        require(names and not missing, f"{r['label']}: missing declarations {missing}")
        if r["kind"] not in ("definition", "remark"):
            require(any(decls[n]["theorem"] for n in names), f"{r['label']}: missing theorem")
    print(f"All {len(ledger):,} statements of the blueprint have Lean declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--no-replay", action="store_true", help="skip the last step, the kernel replay")
    parser.add_argument("--incremental", action="store_true",
                        help="replay only the modules that changed since the last successful replay")
    args = parser.parse_args()
    subprocess.run(["lake", "build", "Curvature", *SHOWCASE], check=True, cwd=ROOT)
    check_pins()
    modules, decls = declarations()
    sources = {"Curvature"} | {".".join(p.relative_to(ROOT).with_suffix("").parts)
                              for p in (ROOT / "Curvature").rglob("*.lean")}
    require(modules == sources, f"Modules and source files differ: {modules ^ sources}")
    print(f"Built {len(modules):,} modules with {len(decls):,} declarations")
    compare()
    check_ledger(decls)
    if not args.no_replay:
        count, total = replay(modules, decls, args.incremental)
        print(f"The kernel accepted {count:,} of {total:,} modules")


if __name__ == "__main__":
    main()
