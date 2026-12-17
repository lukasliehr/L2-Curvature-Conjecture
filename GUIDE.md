# Manuscript guide and build reference

**Revised candidate proof, 16 December 2026.** This edition has two main theorems. The first constructs a solution. The second gives estimates on a prescribed smooth solution, with each order treated separately. The review covers the recorded arguments on their stated inputs. Self-containment over mathlib and global proof optimality have not been established. No Lean source was written or run.

[Portable TeX and indexes](output/curvature-tex.zip) · [Full PDF](output/pdf/curvature-working.pdf) · [Full TeX](manuscript/main.tex) · [Whole-project audit](audit/FINDINGS.md) · [Page index](audit/page-index.tsv)

## The two main theorems

| Result | Scope | Where to read |
|---|---|---|
| [Theorem 1.19](manuscript/S001-01d-main.tex#L1) | Uniform existence and labelled comparison for smooth one-ended maximal vacuum data with all initial sizes finite | [Full manuscript, page 19](output/pdf/curvature-working.pdf#page=19) |
| [Theorem 1.20](manuscript/S001-01e-given-development.tex#L10) | A priori bounds on a given smooth admissible development. The low estimate uses only the low size and volume radius. At order $m$ require $P_m<\infty$ independently of higher orders. | [Full manuscript, page 23](output/pdf/curvature-working.pdf#page=23) · [30-page reader](output/pdf/given-development.pdf) · [Reader TeX](reader/given/given-development.tex) |

Theorem 1.20 applies throughout $J\cap[0,T]$, including every attained endpoint. It makes no claim of extension beyond the interval $J$ of the given development. See [the precise comparison and proof audit](audit/GIVEN.md), [the ten additional arguments](audit/given-review.tsv), [direct input list](audit/given-inputs.tsv), [pinned library notes](audit/given-library.tsv) and [the separate dependency order](audit/given-order.tsv).

To read the arguments added for Theorem 1.20, use either command below. The second command includes the statements of the shared inputs, once each.

~~~sh
python3 scripts/extract.py thm:given-development --closure --after thm:main
python3 scripts/extract.py --stage given_development --inputs
~~~

## Full review and shorter proof

The [latest review](audit/READINESS.md) covers the hypotheses of the cited library results and changes to the proof. The two theorem statements are unchanged. The revision edits 140 labelled units and removes 27 from the active proof. The [full route review](audit/COMPLETION.md) describes the continuation argument and compares reading costs. The existence theorem uses 7,788 units. The second theorem uses 7,769, with 7,759 shared. Together the proofs use 7,798 units.

* [All changes in this pass](audit/readiness-changes.tsv) · [Changed statements](audit/declaration-changes.tsv) · [Checks of specialized results](audit/specialization-uses.tsv) · [Savings by target](audit/readiness-routes.tsv) · [Use notes for 3,225 library references](audit/foundation-review.tsv)
* [All active arguments](audit/review-all.tsv) · [Decisions on the previous queue](audit/closing-pass.tsv) · [Changes from the previous edition](audit/completion-delta.tsv)
* [Earlier completion checks](audit/closing-library.tsv) · [Pinned source index for the full manuscript](audit/library-locations.tsv) · [Library citations by statement](audit/library-uses.tsv)
* [All split TeX files](audit/split-files.tsv) · [Dependency order](audit/completion-order.tsv) · [Small proof groups](audit/batches.tsv) · [Comparison of reading orders](audit/batch-cost.tsv)

The largest simplifications are in scalar elliptic inversion, local Harnack for a positive lapse, intrinsic recovery, and continuation. The local scalar estimate now uses pointwise coefficient bounds on compact buffers. The review describes the narrower intermediate hypotheses and their applications.

## Signed angular estimate and optical preparation

Start with the [dedicated mathematical audit](audit/ANGULAR.md). It distinguishes the sphere inequality, the physical signed estimate conditional on four fields, and the verification of those fields. The [cost comparison](audit/analytic-cost.tsv) records the effects of the changes on each route.

| Selection | Source and PDF | Contents |
|---|---|---|
| Round-sphere inequality | [TeX](reader/sphere/sphere.tex) · [8 pages](output/pdf/sphere.pdf) | Four chapters with all 12 explicitly cited units, including the theorem. Begin on page 5 for the finite polynomial proof. [Dependency order](audit/sphere-order.tsv) |
| Signed angular estimate and optical preparation | [TeX](reader/angular-reader.tex) · [384 pages](output/pdf/angular-reader.pdf) | 37 chapters and 526 complete units from the manuscript. [Reader and master pages](audit/angular-reader.tsv) · [Inputs outside the reader](audit/angular-inputs.tsv) |

Both selections retain the main volume's numbering. Store the PDFs together for links to external results. The reader sources are generated from the working text. Edit the working sources or their replacement manifests before regenerating the readers.

### Proof order and review evidence

[Every reader statement](audit/reader-review.tsv) · [All direct inputs](audit/reader-suppliers.tsv) · [Combined signed and optical graph](audit/focus-review.tsv) · [Pinned library sources](audit/reader-library.tsv) · [Signed review](audit/signed-review.tsv) · [Optical preparation and applications](audit/preparation-review.tsv) · [Dependency order](audit/completion-order.tsv) · [New work by stage](audit/completion-cost.tsv)

The sphere proof is independent of optical theory. In the longer reader use chapter 1 for the hypotheses, chapters 12–19 for the signed calculation and 25–31 for its supporting arguments. Chapters 2–11 construct the hypotheses. Chapters 21–24 treat the strip, Fourier product and distinct-shell estimates. The remaining chapters supply the optical and error arguments in greater detail.

The [local reviews](audit/review-all.tsv) cover all 4,905 labels in the combined graph and all 5,566 through the physical error estimate. The [coverage table](audit/total-coverage.tsv) separates these roots from the full theorem. A local review checks an inference with the cited inputs granted. It can miss hidden assumptions and incompatible library applications.

The working proof has **7,798 reachable labelled results** and 5,633 pages. The [full proof index](audit/page-index.tsv) maps every label to its exact TeX file and first PDF page. Earlier pass notes are historical. See [the revision guide](audit/NOTES.md) for what has been superseded.

## What is on disk

| Location | Purpose |
|---|---|
| [SPLIT-CLEAN](SPLIT-CLEAN/) | Untouched snapshot of [the requested folder](https://github.com/lukasliehr/L2C/tree/a04e3224b1b5bb11128908944789409be7a2d062/SPLIT-CLEAN). All 366 file sizes and Git blob hashes match [the manifest](audit/source-blobs.tsv). |
| [manuscript](manuscript/) | The edited TeX. The main file includes 1,462 section files and a bibliography. The [split index](audit/split-files.tsv) maps all revised files to their parents. File numbers differ from printed section numbers. |
| [repairs](repairs/) | Proposed mathematical and editorial changes. Each apply.tsv gives inclusive original line ranges and TeX replacements. A dash deletes the span. [Subsequent replacements](repairs/readiness/changes.tsv) identify the exact preceding text and the revised unit by SHA-256. Global reference redirects and typography rules are in [working.py](scripts/working.py). |
| [audit](audit/) | Review notes, source and revised dependency graphs, coverage, targeted library checks and the [build summary](audit/summary.json). |
| [scripts](scripts/) | Reproducible extraction, comparison and build tools. These use Python's standard library, pdfLaTeX and Poppler pdfinfo for PDF destinations. |

The source is from main at commit **a04e3224b1b5bb11128908944789409be7a2d062**. The July mathlib revision comes from the manuscript. The [angular links](audit/companion-links.tsv) and [second-theorem links](audit/given-companion-links.tsv) use the named destinations in the full PDF. The two supplementary upstream inventories are [the pending statements](https://github.com/lukasliehr/L2C/blob/a04e3224b1b5bb11128908944789409be7a2d062/work/gaps/formal/UH-notrun-statements.tsv) and [the historical library review list](https://github.com/lukasliehr/L2C/blob/a04e3224b1b5bb11128908944789409be7a2d062/work/gaps/formal/mathlib-unknown-2026-10-13.txt). This commit identifies the upstream snapshot. The current text is in [manuscript](manuscript/).

## Read and check an argument

Start at [Theorem 1.19](manuscript/S001-01d-main.tex#L1), page 19. The closed-interval construction is [Proposition 163.96](manuscript/S208-06b-end-atlas.tex#L286), page 5613. The declaration, its Uses annotation and proof stay together. The working files omit the repeated context formerly appended after each input terminator.

The [reading plan](audit/COMPLETION.md) divides the proof into 1,504 groups and keeps each proof intact. The targets are 24 KiB of proof text and 96 KiB including prerequisites. The [index](audit/batches.tsv) flags the 43 singletons that exceed a target. To read the first group and the concluding group run

~~~sh
python3 scripts/extract.py --batch 1 --inputs --library
python3 scripts/extract.py --batch 1504 --inputs
~~~

Use the flag --hypotheses for source pointers and short notes about the hypotheses of every named library citation in the excerpt. The notes are grouped by name.

To inspect just one proof with the statements it directly cites, run this from the workspace root.

~~~sh
python3 scripts/extract.py st:p1-signed:theorem --inputs
python3 scripts/extract.py st:fm025-1:schwartz-seminorms --hypotheses
~~~

Omit the flag for the argument alone. For the entire sphere argument in proof order, or only the additional labelled steps beyond a known set of results, use the following examples. Each includes every selected statement with its proof once.

~~~sh
python3 scripts/extract.py st:p1-sphere:upper --closure
python3 scripts/extract.py st:p1-signed:theorem --closure --after st:p1-pullback:domain --after st:p1-sphere:upper
~~~

For a small reading assignment, choose an inclusive range in [completion order](audit/completion-order.tsv). The first example includes statements for dependencies outside that range exactly once. The second prints only the 135 additional units of the signed estimate after the earlier stages in that order.

~~~sh
python3 scripts/extract.py --steps 7 9 --inputs
python3 scripts/extract.py --stage signed_estimate
~~~

The excerpt is intended for reading. Refer to [the preamble](manuscript/main.tex), [global conventions](manuscript/S003-01.tex), section introductions and any local standing hypotheses as needed. The dependencies are explicit citations. The extractor cannot resolve tacit assumptions.

Use [working-order.tsv](audit/working-order.tsv) for dependency order and [working-edges.tsv](audit/working-edges.tsv) for every direct citation. The much smaller [scheduling graph](audit/scheduling-edges.tsv) preserves reachability and is only for ordering work. A direct citation removed from the scheduling graph can still be essential to the proof. [pending-review.tsv](audit/pending-review.tsv) reconciles all 142 upstream review rows and gives their new locations or exclusion status.

## Reproduce the build

Run the following command to typeset the existing manuscript. It preserves current TeX edits and writes [the PDF](output/pdf/curvature-working.pdf).

~~~sh
bash scripts/typeset.sh
~~~

**Use a disposable clone for full regeneration.** Preserve any direct edits to the working TeX first. The second command below regenerates it from the immutable snapshot and the patch manifests. Run from the workspace root.

~~~sh
python3 scripts/route.py
python3 scripts/working.py
bash scripts/typeset.sh
python3 scripts/validate.py
python3 scripts/angular_reader.py
python3 scripts/angular_reader.py --sphere
python3 scripts/angular_reader.py --given
python3 scripts/check_angular.py
python3 scripts/review.py --complete
python3 scripts/reader_sources.py
python3 scripts/closing.py
python3 scripts/check_links.py
python3 scripts/check_given.py
python3 scripts/readiness.py
python3 scripts/check_foundations.py
python3 scripts/edition.py
python3 scripts/package_tex.py
sha256sum output/curvature-tex.zip output/pdf/*.pdf > output/SHA256SUMS
~~~

For an independent build from the portable archive, run the following check. It compares all files to the working tree, tests selection of individual arguments and proof ranges, and compiles all four volumes from scratch in a temporary directory. Add the option `--readers-only` to skip the large volume.

~~~sh
python3 scripts/verify_archive.py
~~~

To check PDF links or build a new layout, put Poppler pdfinfo on the executable search path or set the PDFINFO environment variable to its absolute path. The current [page corrections](audit/page-adjustments.tsv) are cached against the TeX reference file. The document checks use the saved library inventory. If the set of cited declarations or their counts change, refresh it between regeneration and validation. The full regeneration above uses the saved source indexes. To repeat the library text scan, fetch the exact [mathlib archive](https://github.com/leanprover-community/mathlib4/tree/520045ab14e26149ee970e2e617ca04b09bde5d6) and run the scanner before validation. If citations change, also regenerate the location and review tables before packaging. The scanner reads the compressed archive in memory. It does not invoke a theorem prover.

~~~sh
archive=$(mktemp)
gh api repos/leanprover-community/mathlib4/tarball/520045ab14e26149ee970e2e617ca04b09bde5d6 > "$archive"
python3 scripts/pin.py "$archive"
python3 scripts/reader_sources.py --archive "$archive" --core
core_archive=$(mktemp)
curl -fLsS https://codeload.github.com/leanprover/lean4/tar.gz/refs/tags/v4.32.1 -o "$core_archive"
python3 scripts/source_locations.py "$archive" --core "$core_archive"
python3 scripts/closing.py
python3 scripts/check_given.py --archive "$archive"
python3 scripts/readiness.py
rm "$archive" "$core_archive"
~~~

The source check also fetches the two core source files at the toolchain tag declared in the archive when given the optional --core flag. The scanner's candidates are starting points for checking a declaration, its namespace and its hypotheses. The evidence for generated names is in [generated-names.tsv](audit/generated-names.tsv). The page index and PDF hash refer to the current local build. Build timestamps can change the PDF hash on a later run.
