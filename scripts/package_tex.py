"""Bundle only the active TeX, its readers and the current reading indexes."""
from route import ROOT, out, rows, LAB, clean
from pathlib import Path
import hashlib, json, zipfile, re

r=json.loads((out/'angular-reader.json').read_text())
s=json.loads((out/'summary.json').read_text())
coverage={v['root']:v for v in rows(out/'total-coverage.tsv')}
focus=sum(1 for _ in rows(out/'focus-review.tsv'))
physical=coverage['st:zp-s180:errors']
assert int(coverage['thm:main']['outside_local_reviews'])==0
b=json.loads((out/'batch-summary.json').read_text())
given=json.loads((out/'given-summary.json').read_text())
assert int(coverage['thm:given-development']['outside_local_reviews'])==0
assert len(list(rows(out/'review-all.tsv')))==s['working_units'] and not list(rows(out/'open-inferences.tsv'))
assert len(list(rows(out/'batches.tsv')))==b['batches']
statement={v['stage']:v for v in rows(out/'completion-cost.tsv')}['signed_estimate']
note=f"""# The bounded L² curvature theorem

Working TeX edition, December 2026. Theorem 1.19 constructs a development for
smooth one-ended maximal vacuum data with finite sizes at all orders.
Theorem 1.20 bounds a given smooth admissible development. At each positive
order it needs initial finiteness only through that order. Both are candidate
proofs. Verification over the stated mathlib revision remains open.
The source snapshot is github.com/lukasliehr/L2C, directory SPLIT-CLEAN at
revision a04e3224b1b5bb11128908944789409be7a2d062. The manuscript's
mathlib revision is 520045ab14e26149ee970e2e617ca04b09bde5d6.

## Entry points

* [The second theorem](manuscript/S001-01e-given-development.tex) and
  [its focused reader](reader/given/given-development.tex) give the estimates
  on a prescribed solution. See [the audit](audit/GIVEN.md) for the proof steps.
* reader/sphere/sphere.tex contains the finite polynomial proof of the
  one-sided angular inequality. Its explicit references are internal.
* reader/angular-reader.tex contains the signed estimate and optical preparation,
  in {r['chapters']} chapters with {r['units']} complete labelled units. Begin with chapter 1.
  For the conditional estimate see chapters 12–19. The rest of the
  optical and analytic inputs are referenced by their main volume numbers.
* manuscript/main.tex is the full working manuscript with {s['working_files']} section files.
  The statements and proofs share the same numbering in all four volumes.

Run pdfLaTeX from each entry point's own directory until references stabilize.
The volume-references.tex file contains the main volume's reference numbers
and named destinations for the current text. Name the full PDF
curvature-working.pdf and keep it beside given-development.pdf and angular-reader.pdf for external
links in viewers supporting links to another document. If the main text
changes, regenerate the reader references from the original workspace.
Page numbers in the indexes refer to the author's build.

## Checking the arguments

Start with the [latest mathematical checks](audit/READINESS.md) and the
[review of the two theorem routes](audit/COMPLETION.md).
The [page index](audit/page-index.tsv) links the labels to the TeX ranges
and first pages in the separate PDF. The TSV files are tab-separated.
The [starting points](audit/starting-points.tsv) list the inputs with no earlier labelled dependencies.
The [full review](audit/review-all.tsv) covers {s['working_units']:,} active labelled
units, including definitions and background remarks. The earlier signed
and optical review covers {focus:,} of these. Each entry checks a local
argument with its stated inputs granted. No proof assistant has been run.
The source checks in the [foundation review](audit/foundation-review.tsv) include
hypothesis notes and pointers to individual library sources. A lexical
location in [the complete inventory](audit/library-locations.tsv) is only
a candidate. Library applications and tacit dependencies need independent
verification. Use [the batch index](audit/batches.tsv) to read small
groups of complete arguments in order. Oversized groups contain a single
argument. The declared thresholds and costs are in audit/batch-summary.json.

The completion order assigns each active unit to the first stage that
needs it. Start with the sphere, then the optical improvement. After
the four hypotheses are proved, the signed estimate adds {statement['new']} units.
The radial estimate is needed later. The same signed theorem statement
now uses a revised definition of prepared prefixes. The second theorem adds {given['added']} labelled arguments
to the construction route. The two routes share {given['shared']:,} arguments.

Use Python 3 from this directory to read individual arguments. For example

~~~sh
python3 scripts/check_foundations.py
python3 scripts/extract.py --batch 1 --inputs --library
python3 scripts/extract.py --batch {b['batches']} --inputs
python3 scripts/extract.py st:p1-signed:theorem --inputs
python3 scripts/extract.py st:fm025-1:schwartz-seminorms --hypotheses
python3 scripts/extract.py st:p1-sphere:upper --closure
python3 scripts/extract.py --steps 7 9 --inputs
python3 scripts/extract.py --stage signed_estimate
python3 scripts/extract.py thm:given-development --closure --after thm:main
python3 scripts/extract.py --stage given_development --inputs
~~~

Steps are inclusive positions in audit/completion-order.tsv. The inputs
option adds only direct citations outside the selection, each declaration
once. These are reading excerpts. Keep the preamble, chapter conventions
and any standing assumptions in view.

The archive includes the working TeX and reading tools. It omits proof-assistant source, historical drafts and build caches.
"""
paths=[]
for d,name in [('manuscript','main'),('reader','angular-reader'),('reader/sphere','sphere'),('reader/given','given-development')]:
    p=ROOT/d/(name+'.tex')
    paths.append(p)
    for k in re.findall(r'\\input\{([^}]+)\}',clean(p.read_text())):
        paths.append(p.parent/(k if k.endswith('.tex') else k+'.tex'))
assert len(paths)==len(set(paths))
assert set(paths)==set((ROOT/'manuscript').glob('*.tex'))|set((ROOT/'reader').rglob('*.tex'))
paths.extend(ROOT/'scripts'/name for name in ('route.py','extract.py','batches.py','check_foundations.py'))
paths.extend([out/'READINESS.md',out/'readiness.json',out/'COMPLETION.md',out/'GIVEN.md',out/'batch-summary.json',out/'given-summary.json',out/'given-development.json'])
paths.extend(out/(base+'.tsv') for base in (
    'unit-hashes','starting-points','declaration-changes','specialization-uses','readiness-changes','readiness-routes','foundation-review','source-followup',
    'working-order','working-edges','page-index','completion-order','completion-cost',
    'closing-pass','closing-review','closing-stages','closing-library','completion-delta',
    'open-inferences','split-files','batches','batch-cost','library-locations','library-uses',
    'working-targets','scheduling-edges','given-review','given-order','given-inputs',
    'given-library','given-development','given-companion-links',
    'angular-reader','reader-review','review-all','review-coverage','total-coverage',
    'outside-review','chapter-review','focus-review','remaining-order','remaining-cost',
    'signed-suppliers','reader-suppliers','signed-review','preparation-review','analytic-cost',
    'sphere-order','sphere-library','reader-library','angular-mathlib','angular-inputs','working-pin-check'))
contents={'README.md':note.encode()}
for p in paths:contents[p.relative_to(ROOT).as_posix()]=p.read_bytes()
contents['SHA256SUMS']=(''.join(f'{hashlib.sha256(v).hexdigest()}  {k}\n' for k,v in sorted(contents.items()))).encode()
dest=ROOT/'output/curvature-tex.zip'
with zipfile.ZipFile(dest,'w',compression=zipfile.ZIP_DEFLATED) as z:
    for k,v in sorted(contents.items()):
        member=zipfile.ZipInfo(k,(2026,12,16,0,0,0))
        member.external_attr=0o100644<<16
        z.writestr(member,v,compress_type=zipfile.ZIP_DEFLATED,compresslevel=7)
with zipfile.ZipFile(dest) as z:
    assert z.testzip() is None
    assert all(z.read(k)==v for k,v in contents.items())
print(dest,len(contents),'files',dest.stat().st_size,'bytes',hashlib.sha256(dest.read_bytes()).hexdigest())
