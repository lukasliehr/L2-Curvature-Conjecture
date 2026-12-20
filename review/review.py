#!/usr/bin/env python3
"""Read the active TeX, locate proof units and print bounded review excerpts.

No generated file under build/ and no history is needed for routine reading.
The parser understands the labelled environments and Uses convention of this
book. It is not a general TeX parser or a proof checker.
"""
import argparse
import bisect
import csv
import heapq
import io
import re
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ORDER = HERE / "order.tsv"
MAIN = "thm:main"
GIVEN = "thm:given-development"
BODY = 24 * 1024
TOTAL = 96 * 1024
ENV = r"theorem|proposition|lemma|corollary|definition|remark|claim"
BLOCK = re.compile(r"\\begin\{(" + ENV + r")\}.*?\\end\{\1\}", re.S)
SPACE = re.compile(r"(?:\s|%[^\n]*\n)*")
WRAPPER = re.compile(r"(?:\{\\(?:raggedright|sloppy|small)|\\begin\{sloppypar\})\s*(?=\\uses)")
USES = re.compile(r"\\uses\s*\{")
PROOF = re.compile(r"\\begin\{proof\}.*?\\end\{proof\}", re.S)
REF = re.compile(r"\\(?:eq|page|auto)?ref\s*\{([^}]+)\}")
LABEL = re.compile(r"\\label\s*\{([^}]+)\}")
LIB = re.compile(r"\\mathlib\{([^}]+)\}")
SECTION = re.compile(r"^\\section\{", re.M)


def check(ok, why):
    if not ok:
        raise ValueError(why)


def rows(path):
    with path.open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))


def clean(text):
    return re.sub(r"(?<!\\)%[^\n]*", "", text)


def brace_end(text, start):
    """start is the first position inside a braced argument."""
    level = 1
    for m in re.finditer(r"\\[{}]|[{}]|(?<!\\)%[^\n]*", text[start:]):
        if m[0] == "{":
            level += 1
        elif m[0] == "}":
            level -= 1
        if not level:
            return start + m.end()
    raise ValueError("Unclosed braced argument near " + text[start:start + 50])


@dataclass
class Unit:
    name: str
    part: int
    section: int
    start: int
    end: int
    first: int
    last: int
    kind: str
    declaration: str
    annotations: str
    proof: str
    text: str

    @property
    def file(self):
        return f"part{self.part:02}.tex"

    @property
    def location(self):
        return f"{self.file}:{self.first}-{self.last}"


def unit_spans(text):
    """Keep declarations, all following Uses blocks and any proof together."""
    pos = 0
    proofs = 0
    for m in BLOCK.finditer(text):
        check(m.start() >= pos, "Overlapping theorem environments")
        pos = m.end()
        annotations = []
        while True:
            i = SPACE.match(text, pos).end()
            wrapper = WRAPPER.match(text, i)
            if wrapper:
                i = wrapper.end()
            uses = USES.match(text, i)
            if not uses:
                break
            pos = brace_end(text, uses.end())
            annotations.append(text[i:pos])
            if wrapper:
                close = "}" if wrapper[0].startswith("{") else r"\end{sloppypar}"
                pos = SPACE.match(text, pos).end()
                check(text.startswith(close, pos), "Unclosed wrapper around Uses")
                pos += len(close)
        proof = PROOF.match(text, SPACE.match(text, pos).end())
        if proof:
            pos = proof.end()
            proofs += 1
        yield m, pos, "\n".join(annotations), proof[0] if proof else ""
    check(proofs == clean(text).count(r"\begin{proof}"), "Unattached proof")


def reach(edges, roots):
    todo, seen = list(roots), set()
    while todo:
        k = todo.pop()
        if k not in seen:
            seen.add(k)
            todo.extend(edges[k] - seen)
    return seen


def topo(edges, users, prefer):
    """Break ties by previous review order, then by manuscript position."""
    ranks = {k: i for i, k in enumerate(dict.fromkeys([*prefer, *edges]))}
    count = {k: len(v) for k, v in edges.items()}
    heap = [(ranks[k], k) for k, n in count.items() if not n]
    heapq.heapify(heap)
    result = []
    while heap:
        _, k = heapq.heappop(heap)
        result.append(k)
        for u in users[k]:
            count[u] -= 1
            if count[u] == 0:
                heapq.heappush(heap, (ranks[u], u))
    if len(result) != len(edges):
        blocked = {k for k, n in count.items() if n}
        path, x = [], min(blocked)
        while x not in path:
            path.append(x)
            x = min(edges[x] & blocked)
        raise ValueError("Citation cycle " + " -> ".join(path[path.index(x):] + [x]))
    return result


class Book:
    def __init__(self):
        main = (ROOT / "main.tex").read_text(encoding="utf-8")
        files = re.findall(r"^\\input\{(part\d\d)\}", main, re.M)
        want = [f"part{i:02}" for i in range(1, len(files) + 1)]
        check(files == want and files, "The master must list each part once in order")
        check(sorted(p.stem for p in ROOT.glob("part*.tex")) == want, "Unexpected part files")
        self.master = main
        self.text, self.titles, self.sections, self.units = {}, {}, {}, {}
        self.owner, self.citations, self.callers = {}, {}, defaultdict(set)
        self.lib = {r["name"]: r for r in rows(HERE / "mathlib.tsv")}
        labels, refs, cites = set(), set(), set()
        for i, stem in enumerate(["main", *files]):
            s = (ROOT / (stem + ".tex")).read_text(encoding="utf-8")
            t = clean(s)
            for x in LABEL.findall(t):
                check(x not in labels, "Duplicate label " + x)
                labels.add(x)
            refs.update(REF.findall(t))
            for keys in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", t):
                cites.update(k.strip() for k in keys.split(","))
            if i:
                self._part(i, s)
        bib = set(re.findall(r"\\bibitem(?:\[[^]]*\])?\{([^}]+)\}", main))
        check(not (cites - bib), f"Missing citations {sorted(cites - bib)}")
        check(not (refs - labels), f"Missing labels {sorted(refs - labels)}")
        self.labels = labels
        self.equations = {}
        for t in self.text.values():
            for m in re.finditer(r"\\begin\{equation\}.*?\\end\{equation\}", t, re.S):
                for label in LABEL.findall(clean(m[0])):
                    self.equations[label] = m[0]
        self.edges, self.library = {}, set()
        for x, u in self.units.items():
            body = clean(u.text)
            self.library.update(LIB.findall(body))
            cited = set(REF.findall(body))
            self.citations[x] = cited
            other = cited - self.owner.keys()
            check(other <= self.equations.keys(), f"{x} has references outside proof units: {other}")
            self.edges[x] = {self.owner[y] for y in cited if y in self.owner} - {x}
            for y in self.edges[x]:
                self.callers[y].add(x)
        check({MAIN, GIVEN} <= self.units.keys(), "Missing theorem root")
        self.construction = reach(self.edges, [MAIN])
        self.prescribed = reach(self.edges, [GIVEN])
        check(MAIN not in self.prescribed and GIVEN not in self.construction,
              "The two main theorems must be independent")
        unlinked = self.units.keys() - self.construction - self.prescribed
        check(not unlinked, f"Unreachable units {sorted(unlinked)[:10]}")
        self.saved = rows(ORDER) if ORDER.exists() else []
        self.sequence = topo(self.edges, self.callers, [v["label"] for v in self.saved])
        self.rank = {x: i for i, x in enumerate(self.sequence, 1)}
        self.depth = {}
        for x in self.sequence:
            self.depth[x] = max((1 + self.depth[y] for y in self.edges[x]), default=0)
        self.batches, self.packets, self.packet_for = {}, {}, {}
        self._split()
        self._schedule()

    def _part(self, i, s):
        self.text[i] = s
        h = re.findall(r"^\\part\{([^{}]+)\}", s, re.M)
        check(len(h) == 1, f"Part {i} needs one title")
        self.titles[i] = h[0]
        lines = [0] + [m.end() for m in re.finditer("\n", s)]
        positions = []
        preceding = len(self.sections)
        for m in SECTION.finditer(s):
            number = len(self.sections) + 1
            title = s[m.end():brace_end(s, m.end()) - 1]
            self.sections[number] = (i, bisect.bisect_right(lines, m.start()), title)
            positions.append(m.start())
        count = 0
        for m, end, notes, proof in unit_spans(s):
            primary = LABEL.findall(clean(m[0]))
            check(primary, f"Unlabelled {m[1]} in part {i}")
            name = primary[0]
            section = preceding + bisect.bisect_right(positions, m.start())
            check(section > preceding, f"{name} outside a section")
            unit = Unit(name, i, section, m.start(), end,
                        bisect.bisect_right(lines, m.start()), bisect.bisect_right(lines, end - 1),
                        m[1], m[0], notes, proof, s[m.start():end])
            self.units[name] = unit
            for y in LABEL.findall(clean(unit.text)):
                self.owner[y] = name
            count += 1
        check(count == len(re.findall(r"\\begin\{(?:" + ENV + r")\}", clean(s))),
              f"Incomplete statement in part {i}")

    def scope(self, x):
        if x not in self.prescribed:
            return "construction"
        if x not in self.construction:
            return "prescribed"
        return "shared"

    def related(self, group):
        return sorted(set().union(*(self.edges[k] for k in group)) - set(group),
                      key=self.rank.get)

    def excerpts(self, group, body=None):
        """Return the input declarations and body, as they will actually print."""
        def source(k, full):
            u = self.units[k]
            role = "argument" if full else "input"
            return f"% {role} {u.location}\n" + (u.text if full else u.declaration) + "\n\n"
        if body is None:
            body = "".join(source(k, True) for k in group)
        needs = self.related(group)
        pre = "".join(source(k, False) for k in needs)
        provided = set(LABEL.findall(clean(pre + body)))
        required = set().union(*(self.citations[k] for k in group))
        for key in sorted(required - provided):
            check(key in self.equations, f"Missing cited display {key}")
            pre += f"% Cited equation {key}\n" + self.equations[key] + "\n\n"
        if pre:
            if len({self.units[k].part for k in group}) == 1:
                pre += f"% Selected text from {self.units[group[0]].file} follows.\n"
            else:
                pre += "% Selected arguments follow.\n"
        return pre, body

    def _fits(self, group, body=None):
        if body is not None and len(body.encode()) > BODY:
            return False
        pre, text = self.excerpts(group, body)
        return len(text.encode()) <= BODY and len((pre + text).encode()) <= TOTAL

    def _split(self):
        """Part packets cover continuous source ranges, including unlabelled prose."""
        for i, text in self.text.items():
            units = [u for u in self.units.values() if u.part == i]
            first, count = 0, 0
            while first < len(units):
                left = units[first - 1].end if first else 0
                end = first
                while end < len(units):
                    right = units[end].end if end + 1 < len(units) else len(text)
                    group = [u.name for u in units[first:end + 1]]
                    if not self._fits(group, text[left:right]):
                        break
                    end += 1
                check(end > first, f"Unit too large for a packet: {units[first].name}")
                count += 1
                key = f"{i:02}.{count:02}"
                group = [u.name for u in units[first:end]]
                right = units[end - 1].end if end < len(units) else len(text)
                self.packets[key] = (group, left, right)
                self.packet_for.update({x: key for x in group})
                first = end

    def _schedule(self):
        # Preserve the reviewed order while valid. Repack after additions or reordering.
        saved = defaultdict(list)
        for r in self.saved:
            saved[int(r["batch"])].append(r["label"])
        if (list(saved) == list(range(1, len(saved) + 1))
                and sum(saved.values(), []) == self.sequence
                and all(self._fits(batch) for batch in saved.values())):
            self.batches = dict(saved)
            return
        batch = []
        for x in self.sequence:
            if batch and not self._fits([*batch, x]):
                self.batches[len(self.batches) + 1] = batch
                batch = []
            batch.append(x)
            check(self._fits(batch), f"Review budget exceeded at {x}")
        self.batches[len(self.batches) + 1] = batch

    def packet(self, key):
        group, left, right = self.packets[key]
        body = self.text[self.units[group[0]].part][left:right]
        return self.excerpts(group, body)

    def sources(self, group):
        for x in group:
            u = self.units[x]
            print(f"{u.location}\t{x}\t{self.scope(x)}")


def ranges(book):
    """Report boundaries of continuous manuscript excerpts."""
    result = {}
    for key, (group, a, b) in book.packets.items():
        i = book.units[group[0]].part
        text = book.text[i]
        start = text.count("\n", 0, a) + 1 + int(bool(a and text[a:a+1] == "\n"))
        last = text.count("\n", 0, b) + int(text[b-1] != "\n")
        result[key] = (i, start, last)
    return result


def map_rows(book, numbers):
    stream = io.StringIO()
    out = csv.writer(stream, delimiter="\t", lineterminator="\n")
    out.writerow("order batch packet part section number page label kind file first last depth inputs callers scope".split())
    for batch, group in book.batches.items():
        for k in group:
            u = book.units[k]
            number, page = numbers[k]
            check(number.startswith(f"{u.section}."), f"Section numbering drift at {k}")
            out.writerow([book.rank[k], batch, book.packet_for[k], u.part, u.section, number,
                          page, k, u.kind, u.file, u.first, u.last, book.depth[k],
                          len(book.edges[k]), len(book.callers[k]), book.scope(k)])
    return stream.getvalue()


def navigation(book, toc):
    """Make Markdown links using the actual TeX source lines and compiled pages."""
    starts = re.findall(r"^\\contentsline \{part\}\{\\tocpart \{Part\}\{(\d+)\}.*\}\}\{(\d+)\}\{", toc, re.M)
    sections = re.findall(r"^\\contentsline \{section\}\{\\tocsection \{\}\{(\d*)\}\{(.*)\}\}\{(\d+)\}\{", toc, re.M)
    check([int(n) for n, _ in starts] == list(book.text), "Missing part in contents")
    check(sections[-1][:2] == ("", "References"), "Missing bibliography")
    check([int(n) for n, _, _ in sections[:-1]] == list(book.sections), "Missing section in contents")
    pages = [int(p) for _, p in starts] + [int(sections[-1][2])]
    spans = ranges(book)
    out = [
        "# Section and review index", "",
        "Read the [theorem scopes and instructions](../README.md) first. "
        "Each PDF link goes to the first page of a section. Each source link goes to its heading. "
        "The packet column lists consecutive excerpts of that part, including its introductory prose.",
        "",
        f"The {len(book.packets)} part packets follow the printed text. "
        f"The {len(book.batches)} batches in [dependency order](order.tsv) put each recorded input before its users. "
        "The two systems cover the same labelled arguments. A single batch can draw from several parts.",
        "",
        "Run these commands from the repository root. The first example lists the packets for Part 8. "
        "The last one prints a batch in dependency order.", "",
        "~~~sh", "python3 review/review.py part 8", "python3 review/review.py packet 08.01",
        "python3 review/review.py batch 1", "~~~", "",
        "Later citations count distinct pairs of labelled arguments. "
        "Prose outside those arguments and implicit mathematical assumptions require separate review."
    ]
    for i, title in book.titles.items():
        name = f"part{i:02}.tex"
        members = [x for x in book.units if book.units[x].part == i]
        later = sum(book.units[y].part > i for x in members for y in book.edges[x])
        packets = [k for k in spans if spans[k][0] == i]
        out += ["", f"## Part {i} · {title}", "",
                f"[{name}](../{name}) · [PDF pp. {pages[i-1]}–{pages[i]-1}](../main.pdf#page={pages[i-1]})"
                f" · {len(members)} arguments · {len(packets)} packets · {later} citations to later parts", "",
                "| Section | TeX heading | PDF page | Packets |", "|---:|:---|---:|:---|"]
        for n, heading, page in sections[:-1]:
            j = int(n)
            part, line, _ = book.sections[j]
            if part != i:
                continue
            end = (book.sections[j+1][1] - 1
                   if j+1 in book.sections and book.sections[j+1][0] == i
                   else len(book.text[i].splitlines()))
            used = [k for k in packets if spans[k][1] <= end and line <= spans[k][2]]
            check(used, f"No packet covers section {j}")
            which = used[0] if len(used) == 1 else f"{used[0]}–{used[-1]}"
            heading = heading.replace("--", "–").replace("|", r"\|")
            out.append(f"| {n} | [{heading}](../{name}#L{line}) | [{page}](../main.pdf#page={page}) | {which} |")
    out += ["", f"[References](../main.pdf#page={pages[-1]}) are in [main.tex](../main.tex).", ""]
    return "\n".join(out)


def verify_groups(book):
    missing = book.library - book.lib.keys()
    check(not missing, f"Unindexed mathlib names {sorted(missing)}")
    check(sum(book.batches.values(), []) == book.sequence, "Incomplete batch coverage")
    check([r["label"] for r in book.saved] == book.sequence, "Stale order. Run make.")
    check(all(book.rank[y] < book.rank[x] for x in book.units for y in book.edges[x]),
          "An input does not precede its caller")
    recorded = {v["label"]: (v["number"], v["page"]) for v in book.saved}
    check(map_rows(book, recorded) == ORDER.read_text(encoding="utf-8"), "Stale index. Run make.")
    for i, text in book.text.items():
        selections = [book.packets[key] for key in book.packets if key.startswith(f"{i:02}.")]
        check("".join(text[a:b] for _, a, b in selections) == text, f"Incomplete part {i}")
        check([x for g, _, _ in selections for x in g] ==
              [x for x in book.units if book.units[x].part == i], f"Missing unit in part {i}")
    for title, iterator in [("packets", (book.packet(k) for k in book.packets)),
                            ("batches", (book.excerpts(g) for g in book.batches.values()))]:
        sizes = [(len(b.encode()), len((a + b).encode())) for a, b in iterator]
        m, n = max(a for a, b in sizes), max(b for a, b in sizes)
        check(m <= BODY and n <= TOTAL, f"{title} exceed size bounds")
        print(f"{len(sizes)} {title}, maxima {m:,} body bytes and {n:,} bytes with inputs")
    print(f"{len(book.text)} parts, {len(book.sections)} sections, {len(book.units):,} units, "
          f"{sum(map(len, book.edges.values())):,} direct dependencies, {len(book.library):,} library names")
    print(f"Construction depth {book.depth[MAIN]}, prescribed-solution depth {book.depth[GIVEN]}, "
          f"shared units {len(book.construction & book.prescribed):,}")


def listing(book, part):
    check(part in book.text, f"Unknown part {part}")
    print(f"Part {part} · {book.titles[part]}")
    others = defaultdict(set)
    for k in book.units:
        if book.units[k].part == part:
            for y in book.edges[k]:
                j = book.units[y].part
                if j != part:
                    others[j].add(y)
    print("Other parts and number of distinct inputs")
    print("  ".join(f"{i:02} ({len(v)})" for i, v in sorted(others.items())))
    print("Packet\tSource lines\tSections\tUnits\tBytes with inputs")
    for key, (i, first, last) in ranges(book).items():
        if i != part:
            continue
        group = book.packets[key][0]
        used = [n for n, (j, line, _) in book.sections.items() if j == i and line <= last]
        start = max((n for n in used if book.sections[n][1] <= first), default=used[0])
        total = len("".join(book.packet(key)).encode())
        span = str(start) if start == used[-1] else f"{start}-{used[-1]}"
        print(f"{key}\t{first}-{last}\t{span}\t{len(group)}\t{total}")


def edges_table(book):
    print("caller\tinput\tin_statement_or_proof\tin_uses")
    def owners(s):
        return {book.owner.get(x) for x in REF.findall(clean(s))}
    for k in book.sequence:
        u = book.units[k]
        content = owners(u.declaration + u.proof)
        notes = owners(u.annotations)
        for x in sorted(book.edges[k], key=book.rank.get):
            print(k, x, int(x in content), int(x in notes), sep="\t")


def proof_plan(book, targets, after):
    """List each target and every recorded prerequisite once, in proof order."""
    def closure(labels):
        names = []
        for label in labels:
            name = book.owner.get(label)
            check(name is not None, f"Unknown argument {label}")
            names.append(name)
        return reach(book.edges, names)

    required = closure(targets)
    covered = closure(after)
    remaining = required - covered
    print("order", "packet", "location", "kind", "label", "local_inputs",
          "direct_library_names", sep="\t")
    library = set()
    for name in book.sequence:
        if name in remaining:
            u = book.units[name]
            names = set(LIB.findall(clean(u.text)))
            library.update(names)
            print(book.rank[name], book.packet_for[name], u.location, u.kind,
                  name, len(book.edges[name]), len(names), sep="\t")
    print(f"{len(required)} units including targets, "
          f"{len(required & covered)} also in the earlier selection, "
          f"{len(remaining)} listed, {len(library)} distinct library names in this list.",
          file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest="cmd", required=True)
    for op, help_text in [
            ("packet", "One continuous part excerpt, e.g. 08.01"),
            ("batch", "One batch in global dependency order, e.g. 1"),
            ("unit", "One complete argument by label, e.g. thm:main")]:
        p = cmd.add_parser(op, help=help_text)
        p.add_argument("key")
        p.add_argument("--body-only", action="store_true", help="Omit direct input declarations")
    cmd.add_parser("part", help="List a part's packets").add_argument("number", type=int)
    cmd.add_parser("export", help="Write one part's review packets under build/").add_argument("number", type=int)
    cmd.add_parser("refs", help="Find direct inputs and users").add_argument("key")
    cmd.add_parser("library", help="Locate library names cited in a unit").add_argument("key")
    plan = cmd.add_parser("plan", help="List targets and all recorded inputs in proof order (TSV)")
    plan.add_argument("targets", nargs="+", metavar="LABEL")
    plan.add_argument("--after", action="append", default=[], metavar="LABEL",
                      help="Omit this earlier target and its recorded inputs (repeatable)")
    cmd.add_parser("edges", help="Print all direct edges as TSV")
    cmd.add_parser("check", help="Check review order and both size limits")
    args = parser.parse_args()
    book = Book()
    if args.cmd == "part":
        listing(book, args.number)
    elif args.cmd == "export":
        check(args.number in book.text, f"Unknown part {args.number}")
        folder = ROOT / "build" / f"part{args.number:02}"
        folder.mkdir(parents=True, exist_ok=True)
        for key in book.packets:
            if key.startswith(f"{args.number:02}."):
                pre, body = book.packet(key)
                path = folder / f"{key}.txt"
                path.write_bytes((pre + body).encode())
                print(path.relative_to(ROOT))
    elif args.cmd == "edges":
        edges_table(book)
    elif args.cmd == "plan":
        proof_plan(book, args.targets, args.after)
    elif args.cmd == "check":
        verify_groups(book)
    elif args.cmd == "refs":
        x = book.owner.get(args.key, args.key)
        check(x in book.units, f"Unknown argument {args.key}")
        book.sources([x])
        for kind, group in [("Inputs", book.edges[x]), ("Callers", book.callers[x])]:
            print(f"{kind} ({len(group)})")
            book.sources(sorted(group, key=book.rank.get))
    elif args.cmd == "library":
        x = book.owner.get(args.key, args.key)
        check(x in book.units, f"Unknown argument {args.key}")
        print("name\tlocator\tmodule\tline\tsource")
        for k in sorted(set(LIB.findall(clean(book.units[x].text)))):
            check(k in book.lib, f"Unindexed library name {k}")
            print(*book.lib[k].values(), sep="\t")
    else:
        if args.cmd == "packet":
            check(args.key in book.packets, "Use a packet ID such as 08.01")
            pre, body = book.packet(args.key)
        elif args.cmd == "batch":
            n = int(args.key)
            check(n in book.batches, f"Unknown batch {n}")
            pre, body = book.excerpts(book.batches[n])
        else:
            x = book.owner.get(args.key)
            check(x in book.units, f"Unknown argument {args.key}")
            pre, body = book.excerpts([x])
        sys.stdout.write(body if args.body_only else pre + body)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError) as err:
        sys.exit(str(err))
