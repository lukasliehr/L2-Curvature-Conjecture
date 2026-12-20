# The bounded $L^2$ curvature theorem

[Full PDF](main.pdf) · [Master TeX](main.tex) · [Section index](review/README.md) · [Review instructions](AGENTS.md)

This is the **20-part review edition** of the mathematical blueprint based on revision 43. The book has **1,825 pages and 138 numbered sections**. It develops a proof for smooth, one-ended, asymptotically flat maximal vacuum data. The argument and its proposed Lean formalization still need independent review. There is no Lean proof certificate.

## The two results

| Result | Scope |
|---|---|
| [Theorem 1.19](part01.tex#L1483) · [page 19](main.pdf#page=19) | Construct a development on a closed interval with uniform bounds. All intrinsic initial orders must be finite. The time and low bound depend on the low size and the lower bound for the unit volume radius. |
| [Theorem 1.20](part01.tex#L1778) · [page 23](main.pdf#page=23) | Estimate a prescribed smooth admissible development on the available interval. A higher estimate requires initial finiteness through the order in question. The proof is independent of Theorem 1.19. |

[Section 2](part01.tex#L3003) explains the argument. [Section 3](part01.tex#L3145) states the conventions and the status of the draft. The construction is assembled in [Section 137](part20.tex#L4347), followed by [uniqueness in Section 138](part20.tex#L8926).

## Read by topic

The master includes one TeX file per part, in the order below. Each part starts at a section boundary. The original 12 parts ranged from about 6 to 540 pages, with introductory material outside them. The new parts range from **62 to 111 pages**. All labelled arguments retain their order and numbers. Forward references remain, especially in the introduction. For a strict order on recorded dependencies, use the [review schedule](review/order.tsv).

| Part | Subject and source | Sections | PDF pages |
|---:|:---|---:|---:|
| 1 | [The main theorems and Fourier analysis](part01.tex) | 1–5 | [6–83](main.pdf#page=6) |
| 2 | [Energy spaces, operators and geometric identities](part02.tex) | 6–10 | [84–190](main.pdf#page=84) |
| 3 | [Elliptic regularity and the harmonic radius](part03.tex) | 11–17 | [191–294](main.pdf#page=191) |
| 4 | [Wave energy and the parabolic graph equation](part04.tex) | 18–21 | [295–371](main.pdf#page=295) |
| 5 | [Heat flow, trace estimates and local existence](part05.tex) | 22–27 | [372–479](main.pdf#page=372) |
| 6 | [Maximal graphs, null measures and registration](part06.tex) | 28–32 | [480–581](main.pdf#page=480) |
| 7 | [Small data and the Coulomb frame](part07.tex) | 33–40 | [582–692](main.pdf#page=582) |
| 8 | [Constraint extension and the initial optical function](part08.tex) | 41–55 | [693–801](main.pdf#page=693) |
| 9 | [Fourier integral operators and the initial inverse](part09.tex) | 56–68 | [802–863](main.pdf#page=802) |
| 10 | [Exterior geometry, transported frames and cap traces](part10.tex) | 69–74 | [864–948](main.pdf#page=864) |
| 11 | [Optical estimates and curvature potentials](part11.tex) | 75–79 | [949–1043](main.pdf#page=949) |
| 12 | [Angular alignment and the optical bootstrap](part12.tex) | 80–84 | [1044–1126](main.pdf#page=1044) |
| 13 | [Signed angular sums and shear](part13.tex) | 85–93 | [1127–1195](main.pdf#page=1127) |
| 14 | [Quadratic contractions and the scalar error](part14.tex) | 94–98 | [1196–1278](main.pdf#page=1196) |
| 15 | [Strichartz estimates for the parametrix](part15.tex) | 99–103 | [1279–1355](main.pdf#page=1279) |
| 16 | [Wave representation and bilinear estimates](part16.tex) | 104–111 | [1356–1453](main.pdf#page=1356) |
| 17 | [Elliptic recovery and higher derivatives](part17.tex) | 112–118 | [1454–1540](main.pdf#page=1454) |
| 18 | [The bootstrap argument and transfer of the bounds](part18.tex) | 119–125 | [1541–1648](main.pdf#page=1541) |
| 19 | [Higher-order energy and local continuation](part19.tex) | 126–132 | [1649–1736](main.pdf#page=1649) |
| 20 | [Continuation, proof of the main theorem and uniqueness](part20.tex) | 133–138 | [1737–1823](main.pdf#page=1737) |

The [references](main.pdf#page=1824) follow Part 20. The title page, preamble, part inputs and bibliography live in [main.tex](main.tex). Compile that file from the repository root. Part files share its notation, numbering and bibliography.

## Start a fresh review

For a review by topic, give an agent a part number and the [review instructions](AGENTS.md). A whole part can still be large. Each of the **458 packets** contains a continuous stretch of one part, preceded by declarations of directly cited arguments outside the selection. A statement stays with its proof. To list Part 8, inspect its first packet or export all its packets under `build/part08/`, run

~~~sh
python3 review/review.py part 8
python3 review/review.py packet 08.01
python3 review/review.py export 8
~~~

For a review in dependency order, follow the **467 batches** in [order.tsv](review/order.tsv). The first batch covers the sphere calculation. Batches can cross part boundaries. The table maps each label to both systems, its PDF page, source lines, depth and theorem scope.

~~~sh
python3 review/review.py batch 1
python3 review/review.py unit thm:given-development
python3 review/review.py refs st:fe001-1:local
python3 review/review.py library st:fe001-1:local
~~~

`refs` lists direct inputs and callers. `library` gives candidate source locations from [the library index](review/mathlib.tsv). Check the exact signatures and hypotheses against Lean `v4.32.1` and mathlib `520045ab14e26149ee970e2e617ca04b09bde5d6`. Some locations are lexical matches or module pointers. A reference alone does not establish an application.

Both packet systems fit 24 KiB of selected text and 96 KiB including the supplied input declarations. These are byte limits. Each excerpt is for reading, with chapter conventions and the proofs of its inputs available separately. To print just the selected text, add `--body-only`. To export the 14,658 direct dependency pairs, run `python3 review/review.py edges > edges.tsv`. The first column is the caller.

## Build and check

Use Python 3.10 or later, Make and pdfLaTeX with AMS classes, amsmath, amssymb, amsthm, geometry, array, mathrsfs and hyperref. The Python tools use only the standard library. The indexed build also uses Poppler `pdfinfo` to locate actual PDF destinations at page breaks. Put it on the search path or set `PDFINFO` to its executable. For a PDF alone, run `pdflatex main.tex` until the references stabilize. The active build works offline and needs no previous checkout.

| Command | Result |
|---|---|
| `make` | Compile the master with the 20 parts in an isolated directory and update `main.pdf`, the section map and the review schedule. |
| `make check` | Check labels, direct dependencies, both theorem scopes, complete packet coverage, size limits and checksums. No TeX installation is needed for this check. |
| `make verify` | Repeat the checks, rebuild from the 21 TeX files and compare the PDF and indexes byte for byte. Different TeX distributions or fonts can change the PDF. |
| `make single` | Create an optional, self-contained TeX copy at `build/full.tex`. Edit the part files and master as the source of truth. |
| `make compare` | Check this reorganization against archived revision 43, including the hashes of all 2,533 labelled arguments, their numbering, dependency graph, batches and bibliography. This historical comparison is separate from ongoing edits. |

The two theorem routes share 2,524 labelled arguments. Eight are specific to construction and one to the prescribed estimate. The longest recorded paths have 30 and 29 edges respectively. Mechanical checks do not prove the mathematics or detect all implicit dependencies.

## Previous material

[Historic_Old](Historic_Old/README.md) preserves the prior GitHub tree and the last 553-file manuscript. No archived file is needed to read, compile or review the current book. Earlier review decisions carry no presumption of correctness.
