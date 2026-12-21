# The bounded $L^2$ curvature theorem

[Full PDF](main.pdf) · [Master TeX](main.tex) · [Full mathematical review](review/third-assessment.md) · [Section index](review/README.md) · [Review instructions](AGENTS.md)

This twenty-part mathematical blueprint is based on revision 43. The **1,861 pages and 138 numbered sections** cover smooth, one-ended, asymptotically flat maximal vacuum data. The [full review](review/third-assessment.md) reports the repairs and the limits of the evidence.

The [Lean formalization](LeanCode/README.md) covers **37.62%** of the blueprint (953 of 2,533 [scheduled labels](LeanCode/ledger.tsv) fully verified). Both main theorems remain open.

The [coverage table](review/coverage.tsv) gives a row for every section. The [change table](review/changes.tsv) records the 552 arguments revised in the mathematical review after the twenty-part checkout at 933df11 and their callers at that stage. Both theorem statements are unchanged from the starting checkout.

## The two results

| Result | Scope |
|---|---|
| [Theorem 1.19](part01.tex#L1586) · [page 20](main.pdf#page=20) | Construct a development on a closed interval with uniform bounds. All intrinsic initial orders must be finite. The time and low bound depend on the low size and the lower bound for the unit volume radius. |
| [Theorem 1.20](part01.tex#L1890) · [page 24](main.pdf#page=24) | Estimate a prescribed smooth admissible development on the available interval. A higher estimate requires initial finiteness through the order in question. The proof is independent of Theorem 1.19. |

[Section 2](part01.tex#L3116) explains the argument. [Section 3](part01.tex#L3258) states the conventions and the status of the draft. The construction is assembled in [Section 137](part20.tex#L4418), followed by [uniqueness in Section 138](part20.tex#L8991).

## Formalization

Use the [restart prompt](LeanCode/RESUME.md) to continue in a new
Codex session. For builds on Worldstream, follow the
[remote workflow](LeanCode/WORLDSTREAM.md). The [handoff](LeanCode/HANDOFF.md) records the current proof work. The
[ledger](LeanCode/ledger.tsv) maps the scheduled labels to declarations and
the [dependency report](LeanCode/verified.tsv) records verified dependencies.
Run `python3 LeanCode/scripts/check.py --summary` for label coverage and
`python3 LeanCode/scripts/check.py` for a build, kernel replay and axiom audit.
The formalization identifies the fixed point with a local smooth branch in
[Theorem 6.16](part02.tex#L952-L1097). It simplifies [Lemma 18.7](part04.tex#L440-L490) by continuous
induction on a regularized energy bound. It also gives a direct contraction
calculation for the current in [Corollary 135.9](part20.tex#L2729-L2855).
The [parameterized ODE proof](part07.tex#L11323-L11374) rescales time
and uses the Volterra inverse to include both endpoints.
[Lemma 7.17](part02.tex#L3459-L3538) obtains the global Hessian by
translations and weak compactness. This removes its dependence on the
local regularity lemma.
The [lower chart inclusion](part03.tex#L7724-L7743) follows by continuous
induction on a segment in the [image of a compact ball](LeanCode/Curvature/Harmonic/Buffer.lean).
[Theorem 17.64](part03.tex#L10330) gives a uniform three-dimensional
[harmonic radius bound](LeanCode/Curvature/Harmonic/RadiusTheorem.lean).
The [proof notes](LeanCode/docs/harmonic.md#uniform-radius) explain the
choice of one numerical constant across manifold universes.
[Lemma 27.50](part05.tex#L10496-L10607) constructs the
[canonical slab](LeanCode/Curvature/Einstein/CanonicalSlab.lean) with uniform
mixed derivative bounds. The two-sided solves in
[Lemma 27.20](part05.tex#L8519-L8584) and [Lemma 27.35](part05.tex#L9416-L9486)
use a single forward evolution from the left endpoint.
[Proposition 27.26](part05.tex#L8799-L8993) gives a
[matching isometry](LeanCode/Curvature/Einstein/Cap.lean) on a neighbourhood
of a compact cap.
[Proposition 32.10](part06.tex#L9070-L9338) proves
[continuation of registered graphs](LeanCode/Curvature/Registration/Crossing.lean)
with the prescribed radius and a neighbourhood of the lifted rim.
[The proof of maximal tangency](part06.tex#L834-L991) uses a
[local minimum of the barrier comparison](LeanCode/Curvature/Graph/MaximalTangency.lean).
[Proposition 17.68](part03.tex#L10565-L10793) gives the
[exterior order estimates](LeanCode/Curvature/Harmonic/Exterior/Orders.lean)
in a fixed harmonic chart. The
[anchored correction](part20.tex#L253-L392) uses local regularity
of the [differentiated flux](LeanCode/Curvature/Weighted/Anchored/Regularity.lean).
[Theorem 42.12](part08.tex#L1173-L1409) is formalized in
[Classical.lean](LeanCode/Curvature/Extension/Classical.lean).
Its prerequisites now use a [telescoping multiplier estimate](part05.tex#L6211-L6224),
[scaled partitions](part08.tex#L857-L870) and
[local differentiation of translated fields](part08.tex#L1079-L1115).
[Theorem 135.13](part20.tex#L3057-L3246) obtains
[intrinsic bounds](LeanCode/Curvature/DivCurl/Recovery.lean) by tracking
the ambient and intrinsic derivative orders separately.
[Exterior wave coordinates](LeanCode/Curvature/Einstein/EndWaves.lean)
and the [logarithmic lapse bound](LeanCode/Curvature/Green/LogLapse.lean)
enter the comparison of developments. [Lemma 28.13](part06.tex#L996-L1163)
identifies the [common strip](LeanCode/Curvature/Registration/CommonStrip.lean)
in the original time and initial labels.
The [resolvent](LeanCode/Curvature/Heat/Resolvent.lean) has a closed,
self-adjoint generator. The [heat notes](LeanCode/docs/heat.md) describe
the weak derivative and form domain. On a
[null face](part07.tex#L2752-L2777), spatial projection gives a smooth
metric for differentiating along the face. The
[graph trace](part04.tex#L4376-L4441) uses the spatial Jacobian on the
compact intersection. The [Bel–Robinson argument](LeanCode/docs/bel.md)
gives the [closed curvature balances](LeanCode/Curvature/Bel/Comparison.lean)
for the time and optical cuts.
[The registered families](LeanCode/Curvature/Registration/Family/Windows.lean)
supply the [smooth a priori estimate](LeanCode/Curvature/Main/Apriori.lean)
of [Proposition 137.43](part20.tex#L7842-L8002), conditional on a common
preparation. The [revised contraction proof](part18.tex#L7062-L7114)
uses bounded real column maps. The [distance bound](part18.tex#L7817-L7841)
follows by induction along approximate segments.
With the same preparation, [the higher estimates](LeanCode/Curvature/Main/Prefix.lean)
apply at any one finite initial order.
[Propagation](LeanCode/Curvature/Introduction/Propagation.lean) removes the
leafwise finiteness assumption in [Lemma 1.29](part01.tex#L3040-L3114).
The proof uses the [closed sections](part19.tex#L2502-L2577)
and the [curvature slot estimate](part19.tex#L4403-L4441).

The [ordered graph construction](LeanCode/docs/graphs.md) gives
one weight and a common time for the family.
The [intrinsic estimates](LeanCode/Curvature/Graph/Intrinsic/Recovery.lean)
hold on the same graphs at every order. The
[closed slab](LeanCode/Curvature/Restart/GraphSlab.lean) has full
Cauchy levels through both boundary faces. The remaining
[normal-coordinate estimates](LeanCode/docs/normal.md) are needed
for the common development in [Theorem 132.13](part19.tex#L8426-L8609).

Use Lean `v4.32.1` with [mathlib at the fixed revision](https://github.com/leanprover-community/mathlib4/tree/520045ab14e26149ee970e2e617ca04b09bde5d6). The [follow-up check](review/third-assessment.md#follow-up-check-before-formalization) records the last corrections and [Lemma 1.18](part01.tex#L1452-L1584) gives a sufficient decay condition for the smooth data. Keep the two theorem statements and their hypothesis lists separate.

1. Begin with [Lemma 1.28](part01.tex#L2993-L3038). Its only inputs are library results. Use the real interval subtype for time and extended nonnegative reals for the sizes. Establish closedness of the sublevel set and apply continuous induction.
2. Follow [entries 2–10](review/order.tsv) with the product estimate, angular pair count, sublevel bound and finite curvature calculation. The last of these can use arrays on four indices before any manifold development.
3. Use the [36 milestones](review/third-assessment.md#formalization-order) to reach the prescribed estimate and then the extra construction arguments. Keep a correspondence between each formal declaration and its TeX label. A batch groups reading material, so a single argument can legitimately require many formal lemmas.

To inspect the first target, its source references and the finite curvature calculation, run

~~~sh
python3 review/review.py unit st:fe001-1:first-loss
python3 review/review.py library st:fe001-1:first-loss
python3 review/review.py plan st:cartan-wave:factor-three
~~~

## Read by topic

The master includes one TeX file per part, in the order below. Each part starts at a section boundary. The original 12 parts ranged from about 6 to 540 pages, with introductory material outside them. The twenty parts range from **63 to 112 pages**. All labelled arguments retain their order and numbers. Forward references remain, especially in the introduction. For a strict order on recorded dependencies, use the [review schedule](review/order.tsv).

| Part | Subject and source | Sections | PDF pages |
|---:|:---|---:|---:|
| 1 | [The main theorems and Fourier analysis](part01.tex) | 1–5 | [6–85](main.pdf#page=6) |
| 2 | [Energy spaces, operators and geometric identities](part02.tex) | 6–10 | [86–192](main.pdf#page=86) |
| 3 | [Elliptic regularity and the harmonic radius](part03.tex) | 11–17 | [193–296](main.pdf#page=193) |
| 4 | [Wave energy and the parabolic graph equation](part04.tex) | 18–21 | [297–374](main.pdf#page=297) |
| 5 | [Heat flow, trace estimates and local existence](part05.tex) | 22–27 | [375–485](main.pdf#page=375) |
| 6 | [Maximal graphs, null measures and registration](part06.tex) | 28–32 | [486–589](main.pdf#page=486) |
| 7 | [Small data and the Coulomb frame](part07.tex) | 33–40 | [590–701](main.pdf#page=590) |
| 8 | [Constraint extension and the initial optical function](part08.tex) | 41–55 | [702–812](main.pdf#page=702) |
| 9 | [Fourier integral operators and the initial inverse](part09.tex) | 56–68 | [813–875](main.pdf#page=813) |
| 10 | [Exterior geometry, transported frames and cap traces](part10.tex) | 69–74 | [876–962](main.pdf#page=876) |
| 11 | [Optical estimates and curvature potentials](part11.tex) | 75–79 | [963–1059](main.pdf#page=963) |
| 12 | [Angular alignment and the optical bootstrap](part12.tex) | 80–84 | [1060–1144](main.pdf#page=1060) |
| 13 | [Signed angular sums and shear](part13.tex) | 85–93 | [1145–1214](main.pdf#page=1145) |
| 14 | [Quadratic contractions and the scalar error](part14.tex) | 94–98 | [1215–1299](main.pdf#page=1215) |
| 15 | [Strichartz estimates for the parametrix](part15.tex) | 99–103 | [1300–1378](main.pdf#page=1300) |
| 16 | [Wave representation and bilinear estimates](part16.tex) | 104–111 | [1379–1480](main.pdf#page=1379) |
| 17 | [Elliptic recovery and higher derivatives](part17.tex) | 112–118 | [1481–1569](main.pdf#page=1481) |
| 18 | [The bootstrap argument and transfer of the bounds](part18.tex) | 119–125 | [1570–1680](main.pdf#page=1570) |
| 19 | [Higher-order energy and local continuation](part19.tex) | 126–132 | [1681–1771](main.pdf#page=1681) |
| 20 | [Continuation, proof of the main theorem and uniqueness](part20.tex) | 133–138 | [1772–1859](main.pdf#page=1772) |

The [references](main.pdf#page=1860) follow Part 20. The title page, preamble, part inputs and bibliography live in [main.tex](main.tex). Compile that file from the repository root. Part files share its notation, numbering and bibliography.

## Start a fresh review

For a review by topic, give an agent a part number and the [review instructions](AGENTS.md). A whole part can still be large. Each of the **472 packets** contains a continuous stretch of one part, preceded by declarations of directly cited arguments outside the selection. A statement stays with its proof. To list Part 8, inspect its first packet or export all its packets under `build/part08/`, run

~~~sh
python3 review/review.py part 8
python3 review/review.py packet 08.01
python3 review/review.py export 8
~~~

For a review in dependency order, follow the **459 batches** in [order.tsv](review/order.tsv). The first ten entries include four standalone lemmas and the six arguments needed for the [Weyl factorization](part18.tex#L8535). The [first-loss argument](part01.tex#L2993) uses continuous induction directly from mathlib. See the [milestones](review/third-assessment.md#formalization-order) for the reason behind this order. Batches can cross part boundaries. The table maps each label to both systems, its PDF page, source lines, depth and theorem scope.

~~~sh
python3 review/review.py batch 1
python3 review/review.py unit thm:given-development
python3 review/check_weyl.py
python3 review/review.py refs st:fe001-1:local
python3 review/review.py library st:fe001-1:local
~~~

The independent [Weyl check](review/check_weyl.py) compares the traced curvature action, crossed contraction and projected table on all 55 basis pairs by integer arithmetic.

`refs` lists direct inputs and callers. `library` gives candidate source locations from [the library index](review/mathlib.tsv). Check the exact signatures and hypotheses against Lean `v4.32.1` and mathlib `520045ab14e26149ee970e2e617ca04b09bde5d6`. The table gives source locations for 1,734 named references. A generator row points to the source of a generated declaration, such as a multiplicative theorem used to obtain its additive version. The other rows locate named declarations directly. The source link alone cannot establish that the hypotheses hold.

To isolate a smaller proof, `plan` prints a tab-separated list of the requested arguments and all their recorded prerequisites, each once in dependency order. Use `--after LABEL` to omit an earlier selection and all its prerequisites. Repeat the flag for multiple earlier selections. The first example gives a stand-alone finite counting lemma. The second gives the six finite-array arguments. The last isolates the change of angular variables and the mask estimate after the one-sided sphere bound.

~~~sh
python3 review/review.py plan st:ff136-1:orders
python3 review/review.py plan st:cartan-wave:factor-three
python3 review/review.py plan st:fd136-3:cross-map st:fd136-3:cross-mask --after st:p1-sphere:upper
~~~

The counts refer to explicit TeX citations. Omitting a selection assumes its results are available.

Both packet systems fit 24 KiB of selected text and 96 KiB including the supplied input declarations. These are byte limits. Each excerpt is for reading, with chapter conventions and the proofs of its inputs available separately. To print just the selected text, add `--body-only`. To export the 14,848 direct dependency pairs, run `python3 review/review.py edges > edges.tsv`. The first column is the caller.

## Build and check

Use Python 3.10 or later, Make and pdfLaTeX with AMS classes, amsmath, amssymb, amsthm, geometry, array, mathrsfs and hyperref. The Python tools use only the standard library. The indexed build also uses Poppler `pdfinfo` to locate actual PDF destinations at page breaks. Put it on the search path or set `PDFINFO` to its executable. For a PDF alone, run `pdflatex main.tex` until the references stabilize. The active build works offline and needs no previous checkout.

| Command | Result |
|---|---|
| `make` | Compile the master with the 20 parts in an isolated directory and update `main.pdf`, the section map and the review schedule. |
| `make check` | Check labels, direct dependencies, both theorem scopes, complete packet coverage, size limits and checksums. No TeX installation is needed for this check. |
| `make verify` | Repeat the checks, rebuild from the 21 TeX files and compare the PDF and indexes byte for byte. Different TeX distributions or fonts can change the PDF. |
| `make single` | Create an optional, self-contained TeX copy at `build/full.tex`. Edit the part files and master as the source of truth. |
| `make compare` | Compare with the revision 43 archive. The reviews changed proofs and dependencies, so this historical equality check is expected to report changes. |

The two theorem routes share 2,524 labelled arguments. Eight are specific to construction and one to the prescribed estimate. The longest recorded paths have 31 and 30 edges respectively. Mechanical checks do not prove the mathematics or detect all implicit dependencies.

## Previous material

The [first assessment](review/first-assessment.md), [second assessment](review/second-assessment.md) and [second-pass changes](review/second-pass.tsv) describe earlier snapshots. The [full assessment and follow-up](review/third-assessment.md) supersede their open-check lists.

[Historic_Old](Historic_Old/README.md) preserves the prior GitHub tree and the last 553-file manuscript. No archived file is needed to read, compile or review the current book. Earlier review decisions carry no presumption of correctness.
