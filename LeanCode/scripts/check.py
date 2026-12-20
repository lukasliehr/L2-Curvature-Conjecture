#!/usr/bin/env python3
"""Build the formalization, replay the project modules and audit the TeX ledger."""
import argparse
from collections import Counter
import csv
import io
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PIN = "520045ab14e26149ee970e2e617ca04b09bde5d6"
TOOLCHAIN = "leanprover/lean4:v4.32.1"
LEDGER = ROOT / "ledger.tsv"
REPORT = ROOT / "verified.tsv"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def output(*args):
    result = subprocess.run(args, text=True, cwd=ROOT, stdout=subprocess.PIPE)
    if result.returncode:
        # Keep actual Lean diagnostics even when the audit emits a large declaration list.
        for line in result.stdout.splitlines():
            if not line.startswith(("module\t", "decl\t")):
                print(line)
        result.check_returncode()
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


def audit():
    modules = set()
    declarations = {}
    for line in output("lake", "env", "lean", "scripts/Audit.lean").splitlines():
        if line.startswith("module\t"):
            modules.add(line.split("\t")[1])
        elif line.startswith("decl\t"):
            decl = json.loads(line.split("\t", 1)[1])
            declarations[decl["name"]] = decl
        else:
            print(line)
    require("Curvature" in modules and declarations, "No project declarations found")
    return modules, declarations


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
    report = io.StringIO()
    write = csv.writer(report, delimiter="\t", lineterminator="\n").writerow
    write(["order", "label", "module", "declaration", "transitive_axioms", "linked_declarations"])
    for entry, tex in zip(ledger, schedule):
        label = entry["label"]
        status = entry["status"]
        names = entry["declarations"].split()
        require(status in ("open", "partial", "verified"), f"{label}: bad status")
        require(bool(names) == (status != "open"), f"{label}: missing or spurious declarations")
        require(bool(entry["remaining"].strip("-")) == (status != "verified"), f"{label}: check obligations")
        for name in names:
            require(name in decls, f"{label}: {name} is missing from the built project")
            decl = decls[name]
            write([entry["order"], label, decl["module"], name,
                   " ".join(decl["axioms"]) or "-", " ".join(links(name, decls, anchors)) or "-"])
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
    parser.add_argument("--record", action="store_true", help="regenerate verified.tsv")
    parser.add_argument("--imports-only", action="store_true",
                        help="while drafting, allow extra sources outside the import graph")
    parser.add_argument("--summary", action="store_true", help="show ledger counts without checking")
    args = parser.parse_args()
    if args.summary:
        summary(rows(LEDGER))
        return
    subprocess.run(["lake", "build", "Curvature"], check=True, cwd=ROOT)
    check_pins()
    with subprocess.Popen(["lake", "env", "leanchecker", "Curvature"], cwd=ROOT,
                          env={**os.environ, "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "5")}) as replay:
        modules, decls = audit()
        require(replay.wait() == 0, "Lean kernel replay failed")
    sources = {"Curvature"} | {".".join(p.relative_to(ROOT).with_suffix("").parts)
                              for p in (ROOT / "Curvature").rglob("*.lean")}
    require(not (modules - sources), f"Missing sources for {modules - sources}")
    if not args.imports_only:
        require(modules == sources, f"Outside Curvature.lean imports: {sources - modules}")
    print(f"Replayed {len(modules)} modules and audited {len(decls)} declarations")
    check_ledger(decls, args.record)
    details = ROOT / ".lake/build/curvature-audit.json"
    details.write_text(json.dumps(decls, ensure_ascii=False, sort_keys=True), encoding="utf-8")


if __name__ == "__main__":
    main()
