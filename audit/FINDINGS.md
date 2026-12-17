# Rigor and proof length

**Verdict.** Retain both the smooth existence result and the a priori result at a single order. The [closing review](COMPLETION.md) accounts for the 2,220 previously pending labelled arguments. The [second theorem audit](GIVEN.md) covers the ten additional units. This is a mathematical assessment of the written arguments. No complete verification over mathlib or proof of global minimality is asserted.

The [dedicated angular audit](ANGULAR.md) compares the new optical and analytic arguments with the preceding working edition. The figures below compare the current full edition and the untouched source.

## Which theorems are being pursued

[Theorem 1.19](../manuscript/S001-01d-main.tex#L1) asks for a common positive time and low bound for all labelled smooth, complete, connected, one-ended maximal vacuum data with \(P_0\le M\), \(v_0\ge\nu>0\), and every \(P_m\) finite. The constants precede the choice of carrier and datum. It also asks for a closed smooth development, a single weighted end atlas, higher bounds at every order on that same interval, and comparison preserving the clock and labels. The statement of the theorem is byte-for-byte unchanged.

[Theorem 1.20](../manuscript/S001-01e-given-development.tex#L10) starts with a given smooth admissible normalized maximal development. It removes global finiteness of every initial size from the low estimate. At each positive order only the initial size through that order must be finite. The proof derives the required finite observer bounds on closed cuts. It stops at times in the given interval.

The benchmark is [Klainerman, Rodnianski and Szeftel, Theorem 2.2 and Remark 2.3](https://arxiv.org/pdf/1204.1767#page=8). Their displayed theorem gives estimates for a given asymptotically flat solution with maximal foliation. The manuscript makes its own end hypotheses precise, adds existence and labelled comparison, and assumes global finiteness of the entire data hierarchy. Smoothness alone on a noncompact manifold does not imply these global bounds. A theorem constructing a solution from data of only finite \(P_0\) would require an additional argument. The literature is used here to identify the target, never as an unproved input.

## Defects found and repaired

| Original file and lines | Why the original inference needs work | Change in this edition |
|---|---|---|
| [S178-01, 19–26](../SPLIT-CLEAN/S178-01.tex#L19) | On the July pin a finite extended seminorm does not imply almost everywhere strong measurability. | State both requirements and prove measurability where used. [Counterexample and affected calls](bootstrap.md) |
| [S026-01, 96–110](../SPLIT-CLEAN/S026-01.tex#L96), [S035-01, 78–92](../SPLIT-CLEAN/S035-01.tex#L78), [S156-01, 1291–1293](../SPLIT-CLEAN/S156-01.tex#L1291), S193–194 and related background statements | The unrestricted triangle inequality for the lower integral is false. Several passages assign infinity to every nonmeasurable input, which the cited revision does not do. | Require almost everywhere strong measurability of each summand. Prove the [extended nonnegative product rule](../manuscript/S009-01.tex#L371) once, including zero and infinite exponents. [Applications at higher order](transfer.md) |
| [S179-02, 2650–2662](../SPLIT-CLEAN/S179-02.tex#L2650) | The retained five terms and the final three miss \(K_m\), which is required in the conclusion. | [Keep all six initial terms](../repairs/bootstrap/S179-closure.tex) and the last three. The interval length may depend on the order. The smallness threshold stays common to all orders. |
| [S208-06, 1180–1316](../SPLIT-CLEAN/S208-06.tex#L1180) | Constructing a product in the labels' universe does not supply a witness in every independently prescribed output universe. | [Code points by membership in a countable base](../repairs/assembly/carrier.tex), lift the small image and transport the full geometric record. |
| [S208-04, 608–617](../SPLIT-CLEAN/S208-04.tex#L608) | The original short-interval trace statement covers the original tags. A restart changes the parent interval. | [Separate the two trace statements](../repairs/editorial/trace-application.tex), with the density \(1/4\) only for continuous copies. |
| [S096-01, 950–969](../SPLIT-CLEAN/S096-01.tex#L950) | The cited absolute-continuity result for a primitive is real-valued on the pin. | [Dominate Hilbert increments by the primitive of the real norm](../repairs/pin-analysis/hilbert-primitive.tex). |
| [S180-02, 1101–1119](../SPLIT-CLEAN/S180-02.tex#L1101) | A spatial index can be confused with the imaginary unit. The constant in the inequality is underspecified. | [Clarify the normal-line calculation](../repairs/reference/normal-lines.tex). |

Both measure-theoretic failures already occur on the probability space with two points, only the empty and whole sets measurable, and total mass one. The function with values \(1,-1\) has absolute value one, yet it has no measurable version since the only null set is empty. The indicator of either singleton has lower integral zero, since its only measurable nonnegative simple minorant is zero. The sum of the two indicators is one. Hence the claimed unrestricted triangle inequality fails at exponent one. See the [pinned definitions](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean#L69-L119) and [triangle hypotheses](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/MeasureTheory/Function/LpSeminorm/TriangleInequality.lean#L52-L53).

See the [latest mathematical checks](READINESS.md) and [list of changes](readiness-changes.tsv) for the subsequent review of both routes.

## How much work each route entails

The counts below are exact for the recorded reference graph in this edition. A unit is a labelled statement with its declaration, annotations and proof, including definitions and remarks. Cost is measured in units and UTF-8 bytes, with no claim that these equal model tokens or future proof effort.

| Goal with its existing suppliers | Units reached | Units saved relative to the complete current target |
|---|---:|---:|
| Signed angular estimate | 4,342 | 3,456 |
| Unit reference developments | 7,019 | 779 |
| Low a priori estimates with preparation | 7,561 | 237 |
| Conditional estimates on a closed prefix | 7,734 | 64 |
| Closed-interval assembly | 7,781 | 17 |
| Theorem 1.19 alone | 7,788 | 10 |
| Theorem 1.20 alone | 7,769 | 29 |
| Both main theorems | 7,798 | 0 |

[Exact roots and totals](working-targets.tsv) · [Source comparison](targets.tsv) · [Excluded statements](excluded.tsv)

Choosing the low estimates alone would change the result and save only 3.0% of the current units. The preparation record still includes results for higher estimates. The finite-prefix estimate is conditional on a bound that must be established separately for continuation. It would be circular to take its conclusion as evidence for that input. The low-only subtotal uses the common preparation. Separating its first three fields could reduce that subtotal. The full construction also consumes the registration, terminal and threshold fields.

The original existence route had 8,626 units and 33,136,182 bytes. The working existence route has 7,788 units and 29,397,167 bytes. The second theorem adds 56,735 bytes in ten units, including six restored from outside the original construction route. Together the two results require 7,798 units and 29,453,902 bytes. The full working TeX totals 29,668,784 bytes. The 78,312,886-byte download includes repeated context and indexes.

### Shortenings that preserve the final statement

- **Foundations.** [One inverse theorem](../manuscript/S010-01b-chart-bracket.tex#L115) handles finite and infinite differentiability, finite-dimensional determinant and injectivity tests, and Banach domains. Invertibility near the base point follows from the same Neumann lemma used elsewhere. The smooth parameter integral, time-coordinate change, phase differentiation and continuity of annular data now use [one coordinate differentiation proof](../manuscript/S004-02.tex#L1). The latter application needs only order zero.
- **Initial Fourier operators.** In [the strong parametrix proof](../manuscript/S028-02d-families.tex#L123) restrict to the invertible block at one parameter. Correct the approximate inverse there by one compact map. Both products approach the identity in operator norm by compactness, strong continuity and adjoint-strong continuity. The Schur complement acts on the finite kernel and cokernel, so rank-nullity computes the index. The path \(A+tF\) with constant parametrix then handles compact perturbations. The sole two remaining consumers are complex Hilbert space applications. This removes the general Fredholm-library bridge and the separate norm-path theorem.
- **Optical analysis.** A finite polynomial and three rotation derivatives give the mixed angular bound with constant \(4\pi\). See the [focused audit](ANGULAR.md). For the localized tensor lift only ranks one and two are needed. A gradient and divergence pairing cancels the scale factors. Smooth backward test waves give local weak uniqueness. The lift requires compact symbol support and \(X\le B\eta\), both provided by its sole application. [Details, sign conventions, and limits of the check](parametrix.md)
- **Reference estimates.** The inverse commutator can use only lower derivatives. For example, with \(r+s=m-2\), place \(d^rA\) in spatial infinity and \(d^{s+2}G\) in spatial \(L^2\). The two indices \(r+1,s+1\) are below \(m\) and sum to \(m\). The normalized error record also avoids rebuilding the spectral graph. [Forcing](bootstrap.md) · [Unit slabs and both orientations](reference.md)
- **Transfer and continuation.** Use smooth closed cuts already supplied by the actual graphs. The scalar estimate and the frame identities suffice without the former S196. The selected higher-order windows need one common physical radius. A transition frozen at one overlap leaf joins the end charts. Integration of the lapse deficit gives a uniform local comparison width without assuming uniform pointwise decay in time. [Transfer](transfer.md) · [Assembly and comparison](assembly.md)

These are local reductions. Several deliberately specialize intermediate results. The historical snapshot retains their former generality.

## What was checked

The earlier review used five agents on distinct parts of the route. Three Astra 6.3 agents at xhigh assisted with the remaining statements, including cross-checks and pinned source comparisons. [All 142 pending labels](pending-review.tsv) have a source-specific entry. S178–179 account for 44, S180 for 63, S188 for 18 and S208 for 17. Of these, 136 remain in the active proof. A local pass means the particular inference was checked on the inputs stated in the notes. It does not certify their proofs. No status is a formal verification.

The independently parsed source graph reproduces exactly the upstream set of 8,626 reachable labels. It counts 54,316 distinct edges over all 9,084 labelled units versus the source README's 54,307. The parser also assigns internal formula labels to their enclosing statements and scans declaration text and annotations. The all-text graph has a mutual reference between the two historical remarks at [S101-01, 627–694](../SPLIT-CLEAN/S101-01.tex#L627) through the displayed demand and its obstruction. Both are outside the target. Neither this mutual reference nor the counts establish a circular proof of the theorem.

The revised graph is acyclic with 47,079 direct edges and longest path 270 edges. Every lemma, theorem, proposition and corollary has a proof environment. Of 1,142 definitions and remarks, 836 have no separate proof environment. Some of these make assertions in prose. In this edition 4,448 edges occur in the declaration or proof without appearing in Uses, and 13,629 occur only in Uses. Scanning only annotations or deleting all annotation-only citations would each give unreliable results.

[Page and source index](page-index.tsv) · [Direct citations](working-edges.tsv) · [Section counts](section-coverage.tsv) · [Prose omitted with obsolete references](excluded-prose.tsv)

The [review by theorem](total-coverage.tsv) accounts for all 5,566 labels through the signed and optical application and 7,798 across the full book. The [decision table](closing-pass.tsv) records the disposition of each previously pending argument. The [current pass](closing-review.tsv) adds the new proofs and omits the retirements. The remaining queue and open-inference table contain headers only.

## Checks that still need independent verification

1. **Check the analytic estimates across chapters.** The [dedicated review](ANGULAR.md) includes [the domain](../manuscript/S136-05d-prepared-domain.tex#L1), [the signed theorem](../manuscript/S136-05l-signed-estimate.tex#L3), [the radial pairing](../manuscript/S147-02c-localized-pairing.tex#L1) and [the preparation theorem](../manuscript/S147-07b-preparation.tex#L1). The argument now uses ordinary Fourier multiplication on smooth inputs, a fixed projected density and a separate one-form torsion estimate. The [direct inputs](reader-suppliers.tsv) include the initial geometric estimates, analytic comparison results and the shear estimates on different sections. Verify their uniform constants and the working hypotheses of every use.
2. **Check the low geometry and extension independently.** Reconstruct the limit atlas and volume lower bound in [compactness](../manuscript/S019-03d-cutoffs.tex#L223), the strong convergence used for [harmonic-radius improvement](../manuscript/S019-04c-compact-balls.tex#L33), and the [single small-data extension](../manuscript/S053-03e-momentum-step.tex#L299). The required extension agrees exactly on the ball, is smooth through the boundary, and has one low threshold for all orders. An order-dependent choice would fail the final quantifiers.
3. **Check registration and continuation without adding regularity.** Verify the [common spacetime](../manuscript/S034-07f-paired.tex#L207), the outflow and overlap requirements of [the registered families](../manuscript/S188-02b-fill.tex#L250), and the uniform restart on the [common atlas](../manuscript/S203-02.tex#L130). One must have finite observer norms on each cut before invoking [the prefix bound](../manuscript/S208-05b-prefix-estimate.tex#L1). The limiting half-open interval and its attached terminal cap require separate arguments.
4. **Verify the foundation in context.** Inspect every background item against the exact declaration and discharge every uncited premise. In particular check the inner-product slot convention, completion versus Borel measure, all zero and infinite exponent cases, and whether a hypothesis holds in the chosen coordinates. Check implicit uses of standing assumptions before accepting deletions solely on reachability.

## Foundation and build evidence

The target remains [mathlib 520045a](https://github.com/leanprover-community/mathlib4/tree/520045ab14e26149ee970e2e617ca04b09bde5d6). Of the historical 69 suspect spellings, 66 appear on the original route. None remains in the current inventory. This involved proving replacements, changing references, and removing unused statements. The old list was not itself a correct inventory of newly introduced declarations. In particular the Fourier basis names live at the root on this revision after the circle namespace closes.

[Historical-name comparison](upstream-names-outcome.tsv) · [Name changes](name-changes.tsv) · [Source scan](working-pin-check.tsv) · [Analysis](pin-analysis.md) · [Geometry](pin-geometry.md) · [Haar measure](pin-haar.md) · [Hilbert spaces](pin-hilbert.md) · [Cutoffs](pin-cutoffs.md)

The [pinned source index](library-locations.tsv) distinguishes declarations, modules, instances and generators. The [full foundation review](foundation-review.tsv) adds a source note and caller list for each of the 3,225 names. The [latest checks](READINESS.md) describe the hypotheses and corrections.

The initial scan of 3,225 distinct library names gives 134 module paths, 2,952 declaration candidates, 113 token-only hits, and 26 missing literal tokens. For the last group see [the source locations for generated declarations and instances](generated-names.tsv). Exact generated identifiers and typeclass inference have not been checked by elaboration. A candidate can be from a different namespace. No lexical result establishes that an application typechecks.

The final build contains 5,633 pages, with no unresolved references, multiply defined labels, missing glyphs, or overfull boxes. The TeX log contains underfull spacing diagnostics. Sample pages in the main and focused volumes were inspected. That sample does not constitute a page-by-page copyedit. The original lowercase script acceleration symbol had no glyph in the selected font. The edition uses a fraktur letter and restores missing spacing commands that otherwise typeset as products of variables.
