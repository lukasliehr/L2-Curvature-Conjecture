# The bounded $L^2$ curvature theorem

[Full PDF](main.pdf) · [Master TeX](main.tex) · [Full mathematical review](review/third-assessment.md) · [Section index](review/README.md) · [Review instructions](AGENTS.md)

This twenty-part mathematical blueprint is based on revision 43. The **2,003 pages and 138 numbered sections** cover smooth, one-ended, asymptotically flat maximal vacuum data. The [full review](review/third-assessment.md) reports the repairs and the limits of the evidence.

The [Lean formalization](LeanCode/README.md) covers **100%** of the blueprint (2,533 of 2,533 [scheduled labels](LeanCode/ledger.tsv) fully verified). Both main theorems are proved, [Theorem 1.19](part01.tex#L1586) as [`Curvature.Final.main_theorem`](LeanCode/Curvature/Final/Continuation/MainResult.lean) and [Theorem 1.20](part01.tex#L1890) as [`Curvature.Final.given_development`](LeanCode/Curvature/Final/Continuation/GivenResult.lean). [Showcase.lean](LeanCode/Showcase.lean) states them for readers with definitions that only use mathlib. The full kernel replay of the library and of both files for readers has passed.

The [coverage table](review/coverage.tsv) gives a row for every section. The [change table](review/changes.tsv) records the 552 arguments revised in the mathematical review after the twenty-part checkout at 933df11 and their callers at that stage. Both theorem statements are unchanged from the starting checkout.

## What has been verified

[Showcase.lean](LeanCode/Showcase.lean) states the theorem in Lean. It imports only [mathlib](https://github.com/leanprover-community/mathlib4) and contains all further definitions, so it can be read without the rest of the repository. The first of its two theorems is the bounded $L^2$ curvature theorem.

> For all $M$ and $\nu>0$ there are a time $T>0$ and constants $C$ and $A_m$ with the following property. Let $(S,g,k)$ be smooth, complete, maximal vacuum initial data with one asymptotically flat end such that $\lVert\mathrm{Ric}\rVert+\lVert\nabla k\rVert\le M$, the volume radius at scales up to one is at least $\nu$, and the norms of all derivatives of $\mathrm{Ric}$ and $\nabla k$ are finite. Then there is a unique smooth solution $\mathbf g=-n^2dt^2+g_t$ of the Einstein vacuum equations on $[0,T]\times S$ with these data whose slices are complete maximal Cauchy hypersurfaces, asymptotically flat continuously in time, and whose lapse $n$ tends to one at infinity. On every slice $\lVert\mathbf R\rVert+\lVert\nabla k\rVert\le C$, and the volume radius is at least $1/C$. For every $m\ge1$, the sum of $\lVert\mathbf D^j\mathbf R\rVert$ over $j\le m$ is at most $A_m$ times the sum of $\lVert\nabla^j\mathrm{Ric}\rVert+\lVert\nabla^{j+1}k\rVert$ over $j\le m$ for the initial data. All norms are $L^2$ norms on the slices.

```lean
theorem bounded_L2_curvature (M ν : ℝ≥0) (hν : 0 < ν) :
    ∃ (T : ℝ) (C : ℝ≥0) (A : ℕ → ℝ≥0), 0 < T ∧ 0 < C ∧ ∀ D : InitialData,
      D.AsymptoticallyFlat → (∀ m, D.size m < ⊤) → D.size 0 ≤ M → ν ≤ volumeRadius D.g →
      ∃ E : Development D T,
        (∀ t ∈ Icc 0 T, E.curvature 0 t + E.secondForm 1 t ≤ C ∧ 1 / C ≤ volumeRadius (E.g t)) ∧
        (∀ m ≥ 1, ∀ t ∈ Icc 0 T,
          ∑ j ∈ Finset.range (m + 1), E.curvature j t ≤ A m * D.size m) ∧
        FlatFamily (Icc 0 T) (fun t => (E.g t).inner) E.k ∧
        ∀ T' : ℝ, ∀ E' : Development D T', ∀ t ∈ Icc 0 (min T T'),
          E'.n t = E.n t ∧ E'.g t = E.g t
```

The second theorem gives the same estimates on every given solution, which is the form of the [published theorem](https://arxiv.org/abs/1204.1767). [Showcase_WithProofs.lean](LeanCode/Showcase_WithProofs.lean) is the same file with the proofs from the library. They depend only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. [The notes](LeanCode/docs/showcase.md) explain the choices, compare the statement with the paper and list the theorems that connect the definitions with the library.

## The two results

| Result | Scope |
|---|---|
| [Theorem 1.19](part01.tex#L1586) · [page 21](main.pdf#page=21) | Construct a development on a closed interval with uniform bounds. All intrinsic initial orders must be finite. The time and low bound depend on the low size and the lower bound for the unit volume radius. |
| [Theorem 1.20](part01.tex#L1890) · [page 25](main.pdf#page=25) | Estimate a prescribed smooth admissible development on the available interval. A higher estimate requires initial finiteness through the order in question. The proof is independent of Theorem 1.19. |

[Section 2](part01.tex#L3116) explains the argument. [Section 3](part01.tex#L3258) states the conventions and the status of the draft. The construction is assembled in [Section 137](part20.tex#L4420), followed by [uniqueness in Section 138](part20.tex#L8993).

## Formalization

Use the [restart prompt](LeanCode/RESUME.md) to continue in a new
Codex session. For builds on Worldstream, follow the
[remote workflow](LeanCode/WORLDSTREAM.md). The [handoff](LeanCode/HANDOFF.md) records the current proof work. The
[ledger](LeanCode/ledger.tsv) maps the scheduled labels to declarations and
the [dependency report](LeanCode/verified.tsv) records verified dependencies.
Run `python3 LeanCode/scripts/check.py --summary` for label coverage and
`python3 LeanCode/scripts/check.py --checkpoint` for the integrated build
and dependency report. Without `--checkpoint` it runs the full kernel replay.
The formalization identifies the fixed point with a local smooth branch in
[Theorem 6.16](part02.tex#L952-L1097). It simplifies [Lemma 18.7](part04.tex#L440-L490) by continuous
induction on a regularized energy bound. It also gives a direct contraction
calculation for the current in [Corollary 135.9](part20.tex#L2731-L2857).
The [parameterized ODE proof](part07.tex#L11325-L11376) rescales time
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
[Lemma 27.50](part05.tex#L10494-L10605) constructs the
[canonical slab](LeanCode/Curvature/Einstein/CanonicalSlab.lean) with uniform
mixed derivative bounds. The two-sided solves in
[Lemma 27.20](part05.tex#L8517-L8582) and [Lemma 27.35](part05.tex#L9414-L9484)
use a single forward evolution from the left endpoint.
[Proposition 27.26](part05.tex#L8797-L8991) gives a
[matching isometry](LeanCode/Curvature/Einstein/Cap.lean) on a neighbourhood
of a compact cap.
[Proposition 32.10](part06.tex#L9062-L9330) proves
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
Its prerequisites now use a [telescoping multiplier estimate](part05.tex#L6209-L6222),
[scaled partitions](part08.tex#L857-L870) and
[local differentiation of translated fields](part08.tex#L1079-L1115).
[Theorem 135.13](part20.tex#L3059-L3248) obtains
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
of [Proposition 137.43](part20.tex#L7844-L8004), conditional on a common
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
Cauchy levels through both boundary faces. The
[normal-coordinate estimates](LeanCode/docs/normal.md) give the weighted
continuity needed for the [common development](LeanCode/Curvature/Restart/Assemble.lean)
in [Theorem 132.13](part19.tex#L8426-L8609).
[Resolvent interpolation](LeanCode/docs/heat.md#fractional-orders-and-spectral-bands)
identifies the fractional norms used for heat bands and the plane
frame comparison. The [parabolic estimates](LeanCode/docs/parabolic.md)
give a common restart time and smooth dependence for the graph equation.
The [initial graph estimates](LeanCode/docs/initial.md) propagate the
spatial bounds on the auxiliary strip given a uniform improvement witness.
The [regular level identities](LeanCode/docs/initial.md#regular-levels)
give the Riccati and lapse equations. The
[graph trace estimate](LeanCode/docs/initial.md#tangential-estimate-for-an-ambient-vector)
and [angular variations](LeanCode/docs/initial.md#angular-variations-on-a-fixed-strip)
control the first variations of the normal and second form.
The [spectral core](LeanCode/Curvature/FIO/Spectral.lean) uses one
sequence for the value and radius norms. The
[interior derivative estimates](LeanCode/docs/parabolic.md#interior-estimates)
cover the upper time face. The
[initial data map](LeanCode/docs/initial.md#traces-and-the-data-map)
uses the same frequency normalization in the two signed branches.

[Lemma 27.60](part05.tex#L11109-L11276) now gives the
[small canonical development](LeanCode/Curvature/Einstein/FixedCylinder.lean)
on a fixed cylinder, including both time caps. The
[exterior geometry notes](LeanCode/docs/exterior.md) describe the
comparison charts and the scaled Hamiltonian.
[Lemma 70.28](part10.tex#L3866-L3985) propagates the momentum shell
[by continuous induction](LeanCode/Curvature/Exterior/RayBounds.lean).

[The local Poisson estimate](LeanCode/Curvature/Exterior/GreenLapse.lean)
combines the two localized energy identities by completing squares in
[Lemma 70.15](part10.tex#L3205-L3308). The
[graph estimates](LeanCode/docs/exterior.md#higher-derivatives-on-the-graph)
give the spatial bounds on a comparison chart once the chart is supplied.

[The comparison charts](LeanCode/Curvature/Exterior/Column.lean)
supply the [coefficient estimates](LeanCode/Curvature/Exterior/Coefficients.lean)
and the [exterior phase bounds](LeanCode/Curvature/Exterior/Phase.lean)
of [Proposition 70.35](part10.tex#L4360-L4549). Both use the same
metric, lapse and dyadic envelope throughout a normal prefix.

[The sharp optical estimate](LeanCode/Curvature/Optical/Bootstrap/Sharp.lean)
of [Theorem 77.19](part11.tex#L8234-L8438) uses the same positive frame
for the curvature potentials and the joint estimates on the trace
gradient and mass. The [operator notes](LeanCode/docs/massive.md#the-joint-estimate)
describe the choice of constants and treatment of the time caps.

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

The master includes one TeX file per part, in the order below. Each part starts at a section boundary. The original 12 parts ranged from about 6 to 540 pages, with introductory material outside them. The twenty parts range from **69 to 120 pages**. All labelled arguments retain their order and numbers. Forward references remain, especially in the introduction. For a strict order on recorded dependencies, use the [review schedule](review/order.tsv).

| Part | Subject and source | Sections | PDF pages |
|---:|:---|---:|---:|
| 1 | [The main theorems and Fourier analysis](part01.tex) | 1–5 | [6–92](main.pdf#page=6) |
| 2 | [Energy spaces, operators and geometric identities](part02.tex) | 6–10 | [93–207](main.pdf#page=93) |
| 3 | [Elliptic regularity and the harmonic radius](part03.tex) | 11–17 | [208–319](main.pdf#page=208) |
| 4 | [Wave energy and the parabolic graph equation](part04.tex) | 18–21 | [320–403](main.pdf#page=320) |
| 5 | [Heat flow, trace estimates and local existence](part05.tex) | 22–27 | [404–523](main.pdf#page=404) |
| 6 | [Maximal graphs, null measures and registration](part06.tex) | 28–32 | [524–635](main.pdf#page=524) |
| 7 | [Small data and the Coulomb frame](part07.tex) | 33–40 | [636–755](main.pdf#page=636) |
| 8 | [Constraint extension and the initial optical function](part08.tex) | 41–55 | [756–875](main.pdf#page=756) |
| 9 | [Fourier integral operators and the initial inverse](part09.tex) | 56–68 | [876–944](main.pdf#page=876) |
| 10 | [Exterior geometry, transported frames and cap traces](part10.tex) | 69–74 | [945–1037](main.pdf#page=945) |
| 11 | [Optical estimates and curvature potentials](part11.tex) | 75–79 | [1038–1140](main.pdf#page=1038) |
| 12 | [Angular alignment and the optical bootstrap](part12.tex) | 80–84 | [1141–1231](main.pdf#page=1141) |
| 13 | [Signed angular sums and shear](part13.tex) | 85–93 | [1232–1306](main.pdf#page=1232) |
| 14 | [Quadratic contractions and the scalar error](part14.tex) | 94–98 | [1307–1398](main.pdf#page=1307) |
| 15 | [Strichartz estimates for the parametrix](part15.tex) | 99–103 | [1399–1484](main.pdf#page=1399) |
| 16 | [Wave representation and bilinear estimates](part16.tex) | 104–111 | [1485–1593](main.pdf#page=1485) |
| 17 | [Elliptic recovery and higher derivatives](part17.tex) | 112–118 | [1594–1688](main.pdf#page=1594) |
| 18 | [The bootstrap argument and transfer of the bounds](part18.tex) | 119–125 | [1689–1808](main.pdf#page=1689) |
| 19 | [Higher-order energy and local continuation](part19.tex) | 126–132 | [1809–1906](main.pdf#page=1809) |
| 20 | [Continuation, proof of the main theorem and uniqueness](part20.tex) | 133–138 | [1907–2001](main.pdf#page=1907) |

The [references](main.pdf#page=2002) follow Part 20. The title page, preamble, part inputs and bibliography live in [main.tex](main.tex). Compile that file from the repository root. Part files share its notation, numbering and bibliography.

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

Both packet systems fit 24 KiB of selected text and 96 KiB including the supplied input declarations. These are byte limits. Each excerpt is for reading, with chapter conventions and the proofs of its inputs available separately. To print just the selected text, add `--body-only`. To export the 14,853 direct dependency pairs, run `python3 review/review.py edges > edges.tsv`. The first column is the caller.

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
