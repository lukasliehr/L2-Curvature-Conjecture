# The bounded L² curvature conjecture

A TeX proof blueprint for the bounded L² curvature theorem, prepared for mathematical review and eventual formalization over mathlib. The **16 December 2026 edition** contains two candidate proofs. The arguments have been reviewed on paper. Formal verification and full self-containment over mathlib remain open.

[**Current TeX**](manuscript/main.tex) · [**Full PDF**](output/pdf/curvature-working.pdf) · [**Portable TeX bundle**](output/curvature-tex.zip) · [**Latest audit**](audit/READINESS.md)

## Continue the work

The current manuscript lives in [manuscript/](manuscript/). Its [main file](manuscript/main.tex) includes 1,462 section files. Use the [page index](audit/page-index.tsv) to locate a statement by label, theorem number or page. The [split index](audit/split-files.tsv) maps the files back to their original chapters.

```sh
gh repo clone lukasliehr/L2-Curvature-Conjecture
cd L2-Curvature-Conjecture
make check
python3 scripts/extract.py --batch 1 --inputs --hypotheses
```

The repository is private. Cloning requires a GitHub account with access. The Python scripts use the standard library. The quick check also uses GNU Make and `sha256sum`.

**For agents**, read [AGENTS.md](AGENTS.md) before editing. Run `make pdf` to preview the current split TeX with pdfLaTeX. The preview goes to `tmp/preview/main.pdf`. Running `scripts/working.py` replaces the working files from the original snapshot and the repair manifests.

## Main statements

| Result | Scope | Entry point |
|---|---|---|
| Theorem 1.19 | Uniform existence, bounds and labelled comparison for smooth one-ended maximal vacuum data with all initial sizes finite | [Statement and proof](manuscript/S001-01d-main.tex#L1) · [Page 19](output/pdf/curvature-working.pdf#page=19) |
| Theorem 1.20 | A priori bounds on a given smooth admissible development. The low estimate uses the initial low size and volume radius. The order-$m$ estimate requires finiteness through that order. | [Statement and proof](manuscript/S001-01e-given-development.tex#L10) · [Page 23](output/pdf/curvature-working.pdf#page=23) |

The two routes share 7,759 of the 7,798 labelled units. [The scope comparison](audit/GIVEN.md) explains why the second theorem does not establish existence from rough data alone.

## Focused readers

| Topic | TeX | PDF |
|---|---|---|
| Sphere inequality | [Standalone argument](reader/sphere/sphere.tex) | [8 pages](output/pdf/sphere.pdf) |
| Signed angular estimate and optical preparation | [Chapters and proofs](reader/angular-reader.tex) | [384 pages](output/pdf/angular-reader.pdf) |
| Estimates on a prescribed development | [Theorem 1.20 and its inputs](reader/given/given-development.tex) | [30 pages](output/pdf/given-development.pdf) |

Keep the full PDF beside the focused PDFs for links back to the main volume. The portable ZIP contains the active TeX, readers, indexes and extraction tools. A full checkout also includes the source snapshot, revision manifests and build tools.

## Review and formalization

- [Proof order](audit/completion-order.tsv) and [1,504 reading groups](audit/batches.tsv) organize the proofs by dependency. [The route review](audit/COMPLETION.md) explains the ordering and size limits.
- [Local assessments](audit/review-all.tsv), [changed declarations](audit/declaration-changes.tsv) and [specialization checks](audit/specialization-uses.tsv) distinguish reviewed inferences from verified proof terms.
- [Library notes](audit/foundation-review.tsv) cover 3,225 names and modules at [mathlib 520045a](https://github.com/leanprover-community/mathlib4/tree/520045ab14e26149ee970e2e617ca04b09bde5d6), with toolchain `v4.32.1`. No Lean project has been started.
- [The guide](GUIDE.md) covers extraction, regeneration, upstream provenance and the full build. Run `make verify` to compare the portable bundle against the checkout and compile all four volumes in a temporary directory.
