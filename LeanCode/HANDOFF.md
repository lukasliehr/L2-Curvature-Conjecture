# Formalization handoff

For an account switch, use the [session prompt](RESUME.md) and
[coordinator instructions](../AGENTS.md#continuing-the-lean-4-formalization).
The new account uses its own weekly meter. On Xeonhetzner open
`/home/lukas/L2C-Lean-Astra-V2` and use the [Worldstream build commands](WORLDSTREAM.md).
Worldstream retains the compiled imports and kernel replay cache.

The checked root includes 2,136 modules and 31,828 audited declarations. The
ledger records 540 of 2,533 complete labels (21.32%) and two partial labels.
Neither main theorem has been formalized. See [the build instructions](README.md)
for reproduction. All paths below are relative to `LeanCode/` unless stated otherwise.

## Resume in schedule order

1. Run `git status --short` and `python3 scripts/check.py --summary`.
   On Xeonhetzner run `python3 scripts/worldstream.py check --incremental`.
   For a local build run `python3 scripts/check.py --incremental`.
   Use the full check for a fresh checkout. Use the first non-verified line of
   [ledger.tsv](ledger.tsv) together with `python3 ../review/review.py unit LABEL`
   and `refs LABEL`. The report lists transitive axioms and edges between
   mapped declarations. Full dependency details are local to the build.
   Use `--incremental` during development to reuse unchanged kernel checks.
2. Entries 1–538 are verified, along with 554 and 971. Entries 539
   and 566 remain partial. Resume with 539,
   [intrinsic estimates by covariant commutation](../part20.tex#L3057-L3246).
   The conclusion is an order-dependent bound chosen before the manifold
   and data. Its inputs are the order, the three cover parameters and the
   single bound B. Keep B = 0 and the case of one derivative.

   [The Gauss bound](Curvature/DivCurl/Recovery/Gauss.lean) gives
   the spatial curvature L² estimate from the zeroth ambient jet and
   the fourth norm of k. [The scalar cutoff argument](Curvature/DivCurl/Recovery/Absorption.lean)
   covers interpolation, uniform absorption and removal of the cutoffs.
   It takes two inequalities on a tail of the sequence. Their geometric
   proofs and the following steps are still required.

   * Begin with [the ambient jets](Curvature/DivCurl/AmbientJets.lean).
     Insert the unit normal or the differential of the embedding in every
     old slot, including derivative slots. Reuse
     [temporal components](Curvature/Tensor/WeightedContractions/Temporal.lean)
     and inject the free spatial indices into the adapted frame with zero
     in each normal slot. This bounds each component array by the full
     length. Sum over the subsets for the factor 2^(4+a). Use
     [the local extensions](Curvature/DivCurl/Extension.lean) for an
     embedding that touches an ambient face.
     The [two optional experiments](docs/entry-539.patch) are restored
     under `.lake/scratch/Frontier/` on Xeonhetzner and excluded from the
     build and ledger. See [scratch commands](WORLDSTREAM.md#entry-539-drafts).
     `Slots.lean` passed a standalone
     check of this pointwise argument. `Regular.lean` still has a type
     mismatch in smooth multilinear evaluation at the currying step.
     Neither experiment is needed to reproduce the checked project.
   * Connect the spatial tensor fields to the bundle sections accepted
     by [global Sobolev](Curvature/Sequence/GlobalSobolev.lean).
     For a finite list as in [Step 1](../part20.tex#L3111-L3134)
     take z to be the sum of the lengths and X the sum of the cutoff
     derivative norms. Derive the L⁶ inequality in `Recovery.cutoff_bound`
     by the product rule and global Sobolev. For the restricted jets,
     use the slot corrections to prove its quadratic inequality. Keep the L² hypothesis
     on the derivative of k and the L⁴ hypothesis on k. The statement
     does not assume an L² bound on k.
   * For the induction keep the first original slot of k as the input
     of [the current](Curvature/Geometry/Current.lean). Apply
     [commutation](Curvature/Tensor/Commutation.lean) to every covariant
     slot and use [weighted contractions](Curvature/Tensor/WeightedContractions.lean).
     The last step traces the differentiated Gauss identity.

   [Exterior cutoff estimates](Curvature/Weighted/ExteriorCutoff/Estimate.lean)
   and [small filled metrics](Curvature/Weighted/SmallFill/Fill.lean)
   use the ordered Cartesian norms. [Compact caps](Curvature/Green/CompactCaps.lean)
   allow the lower bound to start farther out. [Local chart estimates](Curvature/Sequence/ChartSobolev.lean)
   give both bounds with one numerical constant.
   [The harmonic coordinate estimates](Curvature/Harmonic/Buffered.lean)
   apply to a smooth covariant two-tensor. For the hypotheses on a
   prescribed window see [the control definition](Curvature/Introduction/Development/Controlled.lean).

   [Small graphs](Curvature/Registration/SmallGraph/Theorem.lean) now
   derives the oriented cap isometry from equality of the two fundamental
   forms. [The conclusion](Curvature/Registration/SmallGraph/Assembly.lean)
   includes the exact terminal domain, the graph estimates at both faces
   and transport of the core. For the half-space atlas, both cutoffs
   and the sign of the physical normal, see the
   [proof notes](docs/registration.md#the-small-graph-problem).

   The [bundle connection](Curvature/Sequence/Bundle.lean) includes all
   ordered derivative slots. See the [tensor notes](docs/tensors.md#derivatives-of-bundle-valued-forms).
   [Weighted inversion](Curvature/Weighted/Euclidean.lean),
   [anchored coordinates](Curvature/Weighted/Anchored.lean) and
   [the exterior order theorem](Curvature/Harmonic/Exterior/Orders.lean)
   are covered in the [weighted notes](docs/weighted.md#exterior-equations-and-coordinate-changes).
   [The integrated graph estimate](Curvature/Einstein/FluxEstimate.lean)
   and [maximal tangency](Curvature/Graph/MaximalTangency.lean) are also complete.
   For entry 566 the remaining tasks are Borel leaf integrals and
   the geometric norm identities. Reuse [the initial sizes](Curvature/Introduction/Size.lean)
   and [isometric pullbacks](Curvature/Geometry/IsometricPullbacks.lean).

   The [registration field](Curvature/Registration/Scalar.lean)
   and [continuation through the lower cap](Curvature/Registration/Crossing.lean)
   are verified. Use the [registration notes](docs/registration.md)
   to distinguish the rim from the strict spatial domain.
   [Green's energy inverse](Curvature/Green/Inverse.lean) and
   [its truncation bounds](Curvature/Green/Truncation.lean) use
   [the weak differential](Curvature/Green/Weak.lean) and
   [the manifold energy space](Curvature/Green/Energy.lean).
   The [intrinsic initial sizes](Curvature/Introduction/Size.lean)
   are `MaximalData.P`, including order zero and infinite values.

   The [canonical solution](Curvature/Einstein/CanonicalSlab.lean)
   has a time and all mixed derivative constants independent of the
   chosen data. [Matching at a compact cap](Curvature/Einstein/Cap.lean)
   covers either inward sign and the product collar clause.
   The [frozen solve](../part05.tex#L9416-L9486) uses a translated
   evolution through zero. The [limit argument](../part05.tex#L9610-L9683)
   passes to a time integral for each fixed spatial point.

   The [matrix-region notes](docs/einstein.md) distinguish operator
   norms from the full Cartesian entry norms. [Local harmonic functions](Curvature/Einstein/LocalWave.lean)
   are constructed on a two-sided cylinder. The [updated argument](../part05.tex#L8519-L8584)
   uses one forward solution on the translated interval. The
   [physical slab](Curvature/Registration/Physical.lean) includes
   the clock translation. [Reversal](Curvature/Registration/Reversal.lean)
   transfers the normal and the second form.

   The [normal parametrization identities](Curvature/Geometry/Temporal/Evolution.lean)
   include both time ends. [Normalized developments](Curvature/Introduction/Development.lean)
   include the initial labels, full clock fibres, Cauchy condition,
   lapse normalization, and vacuum up to the boundary. The
   [time and level notes](docs/temporal.md) explain the regularity
   distinction and [normal product](Curvature/Geometry/NormalProduct.lean).
   The continuation proof in [Part 20](../part20.tex#L5099-L5140)
   uses one interval of existence for nearby initial states.

   [Initial data](Curvature/Introduction/Maximal.lean) include the
   vacuum constraints on the labelled carrier. The [end chart](Curvature/Introduction/End.lean)
   and [volume radius](Curvature/Introduction/VolumeRadius.lean) are
   separate. See also the [manifold energy space](Curvature/Hilbert/ManifoldEnergy.lean)
   and [measurable sections](Curvature/Hilbert/Sections.lean).

   The [uniform harmonic radius theorem](Curvature/Harmonic/RadiusTheorem.lean)
   is proved as `Curvature.Harmonic.radius_theorem`. Apply
   `radius_lower_bound` for the bound on a given manifold.
   [The corrected chart](Curvature/Harmonic/Finish/Chart.lean) uses
   the [window energy solution](Curvature/Elliptic/WindowEnergy.lean)
   and the cutoff coefficient. [The small model](Curvature/Harmonic/SmallCarrier.lean)
   makes the positive constant uniform across all carrier universes.
   See the [proof notes](docs/harmonic.md#uniform-radius).

   The [compactness theorem](Curvature/Harmonic/Compactness.lean) is
   proved at scale one. Its [Euclidean identification](Curvature/Harmonic/Compactness/Identify.lean)
   depends on the [flat chart proof](Curvature/Harmonic/Flatten.lean),
   [chains](Curvature/Harmonic/LimitChains.lean), [growth](Curvature/Harmonic/LimitGrowth.lean)
   and [transition convergence](Curvature/Harmonic/Transition.lean).
   [Spatial scaling](Curvature/Geometry/SpatialScaling.lean) includes
   extended distances, volume and the square integral. The [spacetime scaling proof](Curvature/Geometry/Scaling.lean)
   includes curvature norms, the spatial jets and the induced volume.

   See the [harmonic chart notes](docs/harmonic.md) for the new proof
   interfaces. [Lemma 17.32](Curvature/Harmonic/RicciFlatSmooth.lean)
   proves the smoothness of the original continuous weak metric.
   [Proposition 17.24](Curvature/Harmonic/FixedChart.lean) proves strong
   convergence on all smaller balls. The [sample selection](Curvature/Harmonic/SelectSamples.lean),
   [chart bounds](Curvature/Harmonic/ChartBounds.lean) and
   [simultaneous smooth limits](Curvature/Harmonic/MetricLimits.lean)
   share one family of labels with explicit thresholds. The
   [metric criterion](Curvature/Harmonic/Flat.lean) requires only the
   three properties in its statement and compact pointed balls.

   [Restriction to a component](../part03.tex#L6870-L6912) is complete.
   The [metric on an open subtype](Curvature/Harmonic/RestrictedMetric.lean)
   agrees on tangent fibres. See [distance and balls](Curvature/Harmonic/ComponentDistance.lean),
   [Ricci and volume](Curvature/Harmonic/RestrictedRicci.lean), and
   [chart transfer and radius](Curvature/Harmonic/Component.lean).
   The ball homeomorphisms are the subtype inclusions on points.
   The [global estimates in gradient norms](../part02.tex#L3584-L3717)
   are proved as [gradient_estimates](Curvature/Elliptic/GradientEstimates.lean).
   The [higher regularity induction](Curvature/Elliptic/GradientEstimates/Regular.lean)
   uses [one derivative of gain](Curvature/Elliptic/GradientEstimates/Gain.lean)
   with [Lemma 7.17](Curvature/Elliptic/QuotientEnergy/Global.lean).
   The [coefficient maxima](Curvature/Elliptic/GradientEstimates/Constants.lean)
   are the actual essential suprema of the derivative operator norms.
   In the [recurrence](Curvature/Elliptic/GradientEstimates/Count.lean)
   `constant a M (j+1)` represents C_j. The [energy identities](Curvature/Elliptic/GradientEstimates/Equation.lean)
   hold for every admissible distinguished coordinate and test.
   [Lemma 11.30](../part03.tex#L1736-L1937) is now complete. The [global
   choice of local weak Hessian](Curvature/Elliptic/DifferenceQuotient/LocalHessian.lean)
   uses [compact cutoffs and local constants](Curvature/Elliptic/DifferenceQuotient/LocalBounds.lean)
   and [gluing by test separation](Curvature/Elliptic/DifferenceQuotient/Glue.lean).
   `LocalHessian.estimate` applies to this same representative on every plateau.
   The [variable-coefficient Hessian estimate](Curvature/Elliptic/DifferenceQuotient.lean)
   is proved as `variable_interior`. It includes the full constant, ordered
   weak Hessian and Cartesian certificate on the open plateau. The
   [commutator limit](Curvature/Elliptic/DifferenceQuotient/Commutator.lean)
   uses an approximation in the restricted measure, with the
   [uniform bound](Curvature/Elliptic/DifferenceQuotient/Uniform.lean)
   and [smooth convergence](Curvature/Elliptic/DifferenceQuotient/SmoothConvergence.lean).
   The 205–317 milestone ends at the uniform harmonic radius.
   See the [chart conventions](Curvature/Harmonic/Chart.lean) and
   [restriction lemma](Curvature/Harmonic/Restriction.lean).
   The [lower ball inclusion](Curvature/Harmonic/Buffer.lean) and
   [distance estimate](Curvature/Harmonic/Distance.lean) use segments in
   a single chart. See the [revised proof](../part03.tex#L7736-L7755).
   [Weak harmonic Ricci-flat metrics](Curvature/Harmonic/WeakMetric.lean)
   use ordered weak jets with pointwise comparability. The local
   [integrability proof](Curvature/Harmonic/Integrability.lean) uses
   the bidegree certificate before imposing either equation. Use
   [pointwise estimates](Curvature/Harmonic/WeakBounds.lean) for the
   smoothness argument at 273. The samples at [entry 274](Curvature/Harmonic/Samples.lean)
   index the positive levels by n+1 and carry a proof of availability for
   each chart. The [diagonal lemma](Curvature/Harmonic/Diagonal.lean)
   handles countably many properties stable under subsequences and
   finite initial changes. Entry 566 still needs Borel leaf integrals
   and the remaining geometric norm identities.

   The [single extension](Curvature/Extension/Classical.lean) completes
   milestone 122–204 as `Curvature.Extension.Classical.single_extension`. The [array convolution](Curvature/Extension/Radial/ArrayConvolution.lean)
   covers the weighted gain. The [right inverse](Curvature/Extension/Radial/RightInverse.lean),
   [residual](Curvature/Extension/Classical/Residual.lean) and
   [selection](Curvature/Extension/Classical/Low/Selection.lean) use the same
   Hilbert classes. See [the extension notes](docs/extension.md)
   for the exact norms, shell summation and the abstract selection lemma. The ball operator
   now has a [uniform estimate at every order](Curvature/Extension/Ball.lean),
   and the [free seed](Curvature/Extension/Classical/Free.lean) is verified.
   The graph closure and smoothness arguments require the same operator
   at every order. The Fourier foundation is described in
   [Sobolev notes](docs/sobolev.md) and [the library map](docs/fourier-background.md).
   The [weighted spaces](docs/weighted.md) use the closed graph of weak
   derivatives in a finite Hilbert sum. See [Products](Curvature/Calculus/Products.lean)
   for the partition formula and uniform bounds including order zero.
3. The [div–curl corollary](Curvature/DivCurl/Assembly.lean) exposes the full
   statement as `Curvature.DivCurl.MaximalVacuum.divcurl_spacetime`. See
   [mixed tensor operations](docs/tensors.md), [geometric jets](docs/geometry.md),
   [distance](docs/distance.md), [volume measures](docs/measure.md) and
   [the Weyl array calculation](docs/arrays.md). The [Part 20 proof](../part20.tex#L2729-L2855)
   now computes the divergence of the current by contraction directly.
4. The [implicit ball theorem](Curvature/Hilbert/Implicit.lean) uses
   `WithLp 1` for the quantitative estimates and the ordinary product for
   local implicit functions. Continuity identifies the closed-ball solution
   at every point. The [partition recurrence](Curvature/Hilbert/Implicit/Constants.lean)
   only uses earlier constants. The [proof in Part 2](../part02.tex#L952-L1097)
   now uses these same steps.
5. The [integrating-factor proof](Curvature/Wave/IntegratingFactor.lean)
   uses continuous induction and a single regularization parameter, as in
   [the revised Part 4](../part04.tex#L440-L490). The [linear system](Curvature/Calculus/ParameterODE.lean)
   uses exponential conjugation for the ordered series and rescaling for
   joint smoothness on the closed slab. Its [Part 7 proof](../part07.tex#L11323-L11374)
   now cites the Volterra and Neumann arguments. The revised
   [dyadic sum](../part05.tex#L6211-L6224) and [boundary estimates](../part08.tex#L857-L870)
   follow the Lean argument. All TeX edits passed
   `make`, `make check` and `make verify` without changes to the part map or
   the source ranges. Neither main statement changed.

## Shared conventions

* Use the actual real interval subtype for time and `ℝ≥0∞` for sizes.
  `firstLoss` works with a nonuniform right-hand extension and an attained
  terminal time. A singleton has no intrinsic time jet. Keep the extension
  from its parent slab. See `Geometry/CapJets.lean`.
* Use Euclidean spaces with `Fin d` coordinates. Distinguish the spacetime
  tangent fibre at a leaf point from the leaf tangent fibre. Prepend the
  newest derivative direction. Explicit components on `Fin 4` are for a
  chosen frame. Their ordinary function-space norm is not the observer norm.
* Keep measures explicit. Work with `MemLp` representatives or `Lp` classes
  as appropriate. Pass between completed and Borel measures using
  `Measure/Completion.lean`. Ordinary Bochner integration requires a complete
  target. Extend operators from a dense core before applying them to classes.
* For first-linear complex pairings reverse mathlib's two inner product
  arguments. The Sobolev weight has square `1 + 4π²‖ξ‖²`. A norm-equivalence
  result alone does not give the required normalization.

## Main statements

Keep the carrier universes arbitrary. Choose time, low bound and the entire
positive sequence of higher constants before the carriers and data. For
`thm:given-development` bound the given interval intersected with the low
time window. Assume only the single requested initial order for each higher
estimate. No extension of the interval is available. For `thm:main` require
all intrinsic initial orders and construct one solution through the closed
cap, with one compact end core and the labelled comparison. Keep the two
proof routes independent. Both statements and all their outstanding
geometric and analytic inputs remain in the blueprint.
