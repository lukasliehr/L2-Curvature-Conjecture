#!/usr/bin/env python3
"""Build a PDF offline from the active TeX and check its review data."""
import argparse
import csv
import hashlib
import io
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

from review import Book, HERE, ORDER, ROOT, check, map_rows, navigation, verify_groups

BUILD = ROOT / "build"
PDF = ROOT / "main.pdf"
HASHES = HERE / "SHA256SUMS"
ARCHIVE = ROOT / "Historic_Old" / "Revision_43" / "curvature-tex.zip"
ORIGINAL = "d7fc749fb9a2096f31c9d99aa81d516a2c12948740ecf74edcb83e3516e5128d"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    return [ROOT / "main.tex", *sorted(ROOT.glob("part*.tex"))]


def hashes():
    files = [*sources(), PDF, ORDER, HERE / "README.md", HERE / "mathlib.tsv"]
    return "".join(f"{sha(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n" for p in files)


def single():
    """Export a convenience copy without maintaining another editable source."""
    def insert(match):
        return (ROOT / (match[1] + ".tex")).read_text(encoding="utf-8").rstrip("\n")
    master = (ROOT / "main.tex").read_text(encoding="utf-8")
    joined, n = re.subn(r"^\\input\{(part\d\d)\}$", insert, master, flags=re.M)
    check(n == len(sources()) - 1 and n > 0 and r"\input{" not in joined,
          "The master has missing or unrecognised inputs")
    BUILD.mkdir(exist_ok=True)
    (BUILD / "full.tex").write_text(joined, encoding="utf-8")
    print("Wrote build/full.tex")


def typeset(folder):
    for path in sources():
        shutil.copyfile(path, folder / path.name)
    command = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
               "-halt-on-error", "-file-line-error", "main.tex"]
    for i in range(1, 6):
        result = subprocess.run(command, cwd=folder, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        output = result.stdout.decode(errors="replace")
        log = (folder / "main.log").read_text(errors="replace") if (folder / "main.log").is_file() else output
        (BUILD / "main.log").write_text(log, encoding="utf-8")
        check(not result.returncode, "pdfLaTeX failed. See build/main.log\n" + output[-1800:])
        current = re.search(r"Output written on .*?\((\d+) pages?", log)
        check(current, "Missing PDF page count")
        print(f"Pass {i} produced {current[1]} pages", flush=True)
        if i >= 2 and not re.search(r"Rerun to get|undefined references|rerunfilecheck Warning|Label\(s\) may have changed", log):
            problems = [s for s in log.splitlines() if re.search(
                r"Warning:|Overfull \\[hv]box|Missing character|^pdfTeX warning", s)]
            check(not problems, "Typesetting issue. See build/main.log\n" + "\n".join(problems[:8]))
            return
    raise ValueError("References did not stabilize. See build/main.log")


def indexes(book, folder):
    """Use the physical destination when a label write precedes a page break."""
    program = os.getenv("PDFINFO") or shutil.which("pdfinfo")
    if not program:
        bundled = Path.home() / ".cache/codex-runtimes/codex-primary-runtime/dependencies/native/poppler/bin/pdfinfo"
        check(bundled.is_file(), "Install Poppler pdfinfo or set PDFINFO to the executable.")
        program = str(bundled)
    data = subprocess.check_output([program, "-dests", str(folder / "main.pdf")],
                                   encoding="utf-8")
    page = {name: n for n, name in re.findall(r'^\s*(\d+) \[.*\] "([^"]+)"', data, re.M)}
    aux = (folder / "main.aux").read_text(encoding="utf-8")
    toc = (folder / "main.toc").read_text(encoding="utf-8")
    anchors = re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}\{.*\}\{([^{}]+)\}\{\}\}$", aux, re.M)
    numbers = {k: (n, page[dest]) for k, n, _, dest in anchors}
    check(book.labels <= numbers.keys(), f"Unresolved labels {book.labels - numbers.keys()}")
    items = re.findall(r"^\\contentsline \{(?:section|part)\}\{.*\}\{(\d+)\}\{([^}]+)\}", toc, re.M)
    check(all(page[dest] == n for n, dest in items), "Contents and PDF destinations differ")
    print(f"Checked {len(numbers):,} PDF labels and {len(items)} contents links.")
    return {ORDER: map_rows(book, numbers), HERE / "README.md": navigation(book, toc)}


def rebuild(book, verify):
    BUILD.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=BUILD) as tmp:
        folder = Path(tmp)
        typeset(folder)
        generated = indexes(book, folder)
        if verify:
            for path, text in generated.items():
                check(path.read_bytes() == text.encode(), f"Rebuilt index differs at {path.name}")
            check(PDF.read_bytes() == (folder / "main.pdf").read_bytes(),
                  "PDF differs. Check the TeX distribution, fonts and source changes.")
            print("Isolated build matches the indexed PDF byte for byte.")
        else:
            # Write only after successful compilation and resolution of every label.
            for path, text in generated.items():
                path.write_bytes(text.encode())
            (folder / "main.pdf").replace(PDF)
            HASHES.write_bytes(hashes().encode())
            print("Updated main.pdf and the review index.")


def compare(book):
    """Check the one-time reorganisation against the preserved source package."""
    check(sha(ARCHIVE.read_bytes()) == ORIGINAL, "Unexpected revision 43 archive")
    with zipfile.ZipFile(ARCHIVE) as z:
        def table(name):
            raw = z.read(f"audit/{name}.tsv").decode("utf-8")
            return list(csv.DictReader(io.StringIO(raw), delimiter="\t", quoting=csv.QUOTE_NONE))
        old = {v["label"]: v["unit_sha256"] for v in table("unit-hashes")}
        actual = {x: sha(u.text.encode()) for x, u in book.units.items()}
        changed = [x for x in set(old) | set(actual) if old.get(x) != actual.get(x)]
        check(not changed, f"Changed argument text or membership: {sorted(changed)[:10]}")
        edges = {(v["from"], v["requires"]) for v in table("working-edges")}
        check(edges == {(x, y) for x in book.units for y in book.edges[x]}, "Changed graph")
        old_index = [(v["label"], v["number"]) for v in table("page-index")]
        numbers = {v["label"]: v["number"] for v in book.saved}
        check(old_index == [(x, numbers[x]) for x in book.units], "Changed order or numbering")
        bib = z.read("manuscript/BIBLIOGRAPHY.tex").decode().strip()
        check(bib in book.master, "Changed bibliography")
        check([v["labels"].split() for v in table("batches")] == list(book.batches.values()),
              "Different dependency batches")
    print(f"Revision 43 matches all {len(old):,} argument hashes, their order, numbers, "
          f"{len(edges):,} direct dependencies, the review batches and the bibliography.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=["pdf", "single", "check", "verify", "compare"])
    task = parser.parse_args().task
    if task == "single":
        single()
        return
    book = Book()
    if task == "pdf":
        rebuild(book, False)
        book = Book()
    verify_groups(book)
    check(HASHES.read_text(encoding="utf-8") == hashes(), "Stale files. Run make.")
    if task == "verify":
        rebuild(book, True)
    elif task == "compare":
        compare(book)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(str(exc))
