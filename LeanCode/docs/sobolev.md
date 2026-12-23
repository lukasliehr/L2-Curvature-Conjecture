# Fourier analysis and weak derivatives

Unless qualified, declarations below are in `Curvature.Sobolev`. The table follows
[the ledger](../ledger.tsv). The scope notes distinguish
the statements checked here from the surrounding material.

| Order | TeX unit | Lean modules and scope |
|---|---|---|
| 33 | [4.1 `st:fourier:conventions`](../../Blueprint/part01.tex#L3461-L3540) | [Fourier](../Curvature/Sobolev/Fourier.lean) sets `Domain d`, `pairing` and `kernel`. [Complexification](../Curvature/Sobolev/Complexification.lean) proves the real inclusion and projection formulas. [Coordinates](../Curvature/Sobolev/Coordinates.lean) gives `essSupport`, `coordinateDirections`, `monomial`, `HasWeakPartial` and `HasWeakGradient`. [Weight](../Curvature/Sobolev/Weight.lean) gives `weight`. [Cutoff](../Curvature/Sobolev/Cutoff.lean) gives `cutoff`, `Mollifier`, `Mollifier.dilate` and `Mollifier.convolve`. [OpenTests](../Curvature/Sobolev/OpenTests.lean) checks extension by zero of tests and local integrability for the translated convolution. The Schwartz convention is checked at 160. |
| 38 | [29.4 `st:xb-031:commuting-partials`](../../Blueprint/part06.tex#L3046-L3114) | [Directional](../Curvature/Sobolev/Directional.lean) proves `directional_perm`, `directional_eq_iteratedFDeriv` and `commuting_partials` for derivatives up to the stated order on an open set. The outermost derivative occupies the first slot. |
| 47 | [4.8 `st:xb-004:extended-representatives`](../../Blueprint/part01.tex#L4121-L4145) | [Representatives](../Curvature/Sobolev/Representatives.lean) proves `extendedRepresentative` for an arbitrary measurable space, plus `trimCompletion` and `lintegral_completion`. |
| 49 | [9.11 `sc:operator:neumann`](../../Blueprint/part02.tex#L6245-L6273) | [Operators](../Curvature/Sobolev/Operators.lean) proves `neumann` in the operator ring. The sum through index N converges in operator norm to the two-sided inverse. The estimate uses the upper bound on the identity norm, so includes the zero space. |
| 131 | [4.16 `st:fourier:background-completion`](../../Blueprint/part01.tex#L4562-L4635) | [Operators](../Curvature/Sobolev/Operators.lean) uses `UniformSpace.Completion.toComplₗᵢ` with `completion_dense` and `completion_inner`. The statements `extension_of_dense_isometry`, `extension_of_dense_submodule` and `extension_to_completion` give existence, uniqueness and equality of operator norms. |
| 133 | [4.17 `st:fm004-1:coordinate-sobolev`](../../Blueprint/part01.tex#L4637-L4688) | [Grid](../Curvature/Sobolev/Grid.lean) proves the three-marginal estimate. [GridLines](../Curvature/Sobolev/GridLines.lean) proves `Grid.coordinate_sobolev_slab` with the planar initial trace. [CoordinateSobolev](../Curvature/Sobolev/CoordinateSobolev.lean) proves `coordinate_sobolev` on Euclidean space. |
| 134 | [4.21 `st:fourier:test-separation`](../../Blueprint/part01.tex#L4950-L5001) | [WeakDerivative](../Curvature/Sobolev/WeakDerivative.lean) proves `test_separation_compact` for the Borel measure. [CompletedTests](../Curvature/Sobolev/CompletedTests.lean) proves `test_separation_completion` by extending each compact restriction by zero and applying [the Bochner representative theorem](../Curvature/Measure/Completion.lean). |
| 135 | [4.29 `st:fm004-1:weighted-interpolation`](../../Blueprint/part01.tex#L5646-L5701) | [Threshold](../Curvature/Sobolev/Threshold.lean) proves `embeddingConstant_lt_top_iff` and `weighted_l1`. [Interpolation](../Curvature/Sobolev/Interpolation.lean) proves `weighted_interpolation` in extended norms and `weighted_interpolation_real` in real norms. |
| 150 | [4.2 `st:fourier:cutoff-choices`](../../Blueprint/part01.tex#L3542-L3583) | [Cutoff](../Curvature/Sobolev/Cutoff.lean) uses the prescribed `Real.smoothTransition` formula, proves the majorant and normalizes the radius-one mollifier. [ComplexTests](../Curvature/Sobolev/ComplexTests.lean) proves `weakDeriv_iff_complex_tests` and `weakDeriv_embed_iff`. |
| 155 | [4.35 `sc:fourier:sobolev-three`](../../Blueprint/part01.tex#L6201-L6298) | [ThreeSmooth](../Curvature/Sobolev/ThreeSmooth.lean) proves `sobolev_three_smooth` for (a). [ThreeCutoff](../Curvature/Sobolev/ThreeCutoff.lean) proves `cutoffError_bound` and `cutoffError_tendsto` for (b). [ThreeApproximation](../Curvature/Sobolev/ThreeApproximation.lean) and [Three](../Curvature/Sobolev/Three.lean) give `sobolev_three` and `sobolev_three_approximation` for (c). |
| 160 | [11.16 `st:fd011-1:schwartz-coordinates`](../../Blueprint/part03.tex#L715-L763) | [SchwartzCoordinates](../Curvature/Sobolev/SchwartzCoordinates.lean) proves `schwartz_coordinates` and `extendedSeminorm_schwartz`. The operator-norm bound sums all ordered coordinate evaluations. The proof counts repeated directions before commuting them. |
| 161 | [4.22 `st:fourier:foundational-fourier`](../../Blueprint/part01.tex#L5003-L5059) | [Fourier](../Curvature/Sobolev/Fourier.lean) proves `schwartz_integrals`, `schwartz_inverse`, `schwartz_derivative` and `schwartz_plancherel`. Use `MonomialDecay.toSchwartz` for the coordinate formulation. |
| 162 | [4.23 `sc:fourier:plancherel`](../../Blueprint/part01.tex#L5061-L5227) | [Fourier](../Curvature/Sobolev/Fourier.lean) proves (a) by `plancherel_extension` and `plancherel` on `Lp E 2 volume`. [WeakFourier](../Curvature/Sobolev/WeakFourier.lean) proves (b) and the multiplier criterion for arbitrary lists. [Multinomial](../Curvature/Sobolev/Multinomial.lean) and [IntegerOrder](../Curvature/Sobolev/IntegerOrder.lean) prove the exact identities of (c). [RealInteger](../Curvature/Sobolev/RealInteger.lean) transfers them to real input. |
| 163 | [4.24 `st:fourier:integral-plancherel`](../../Blueprint/part01.tex#L5229-L5286) | [IntegralPlancherel](../Curvature/Sobolev/IntegralPlancherel.lean) proves `integral_plancherel` for a single representative in both spaces. [Fourier](../Curvature/Sobolev/Fourier.lean) supplies absolute convergence at every frequency, continuity, invariance under a.e. equality and the uniform bound with constant one. |
| 164 | [4.25 `st:fourier:Hs-def`](../../Blueprint/part01.tex#L5291-L5393) | [Hs](../Curvature/Sobolev/Hs.lean) constructs the complex Hilbert space, its dense Schwartz embedding and its weighted integrals. [Inclusion](../Curvature/Sobolev/Inclusion.lean) constructs the inclusions and physical realization. [TestAction](../Curvature/Sobolev/TestAction.lean) proves compact smooth frequency density, absolute integrability of the bilinear action and its formula. [Conjugation](../Curvature/Sobolev/Conjugation.lean) and [RealSpace](../Curvature/Sobolev/RealSpace.lean) construct the closed real Hilbert subspace and identify all real physical classes. |
| 165 | [4.26 `sc:fourier:hilbert-spaces`](../../Blueprint/part01.tex#L5395-L5469) | [TestAction](../Curvature/Sobolev/TestAction.lean) and [Hs](../Curvature/Sobolev/Hs.lean) give (a). [SchwartzDensity](../Curvature/Sobolev/SchwartzDensity.lean) gives (b). [Seminorm](../Curvature/Sobolev/Seminorm.lean), [Compatibility](../Curvature/Sobolev/Compatibility.lean) and [TestAction](../Curvature/Sobolev/TestAction.lean) give (c). [Inclusion](../Curvature/Sobolev/Inclusion.lean) proves (d). [IntegerOrder](../Curvature/Sobolev/IntegerOrder.lean) and [Gradient](../Curvature/Sobolev/Gradient.lean) give (e). |
| 166 | [4.30 `sc:fourier:embedding`](../../Blueprint/part01.tex#L5703-L5791) | [Embedding](../Curvature/Sobolev/Embedding.lean) constructs the continuous representative and proves its uniqueness, decay and supremum estimate. [EmbeddingDerivative](../Curvature/Sobolev/EmbeddingDerivative.lean) and [RealEmbedding](../Curvature/Sobolev/RealEmbedding.lean) prove the derivative statements of (b). [Interpolation](../Curvature/Sobolev/Interpolation.lean) gives `Hs.interpolation` and `Hs.real_interpolation` for (c). |
| 167 | [4.43 `st:fd004-1:real-sobolev`](../../Blueprint/part01.tex#L6888-L6928) | [RealInteger](../Curvature/Sobolev/RealInteger.lean) proves `Hs.mem_real_integer_iff`. [RealSobolev](../Curvature/Sobolev/RealSobolev.lean) proves `Hs.dense_real_compact`, `Hs.real_integer_norm_sq`, `Hs.real_integer_norm_bounds`, `Hs.real_exists_gradient` and `Hs.real_norm_one_sq`. |
| 193 | [25.1 `st:fm027-1:local-tools`](../../Blueprint/part05.tex#L5862-L5895) | [LocalTools](../Curvature/Sobolev/LocalTools.lean) gives `local_cutoff`, `HasWeakDeriv.closed` and `closed_weak_partials`. The hypotheses use convergence on every compact subset and include local square integrability of the limits. |
| 195, convolution estimates | [25.5 `sc:ce-radial:first-order`](../../Blueprint/part05.tex#L6128-L6310) | [HomogeneousConvolution](../Curvature/Sobolev/HomogeneousConvolution.lean) proves `Curvature.Extension.Radial.homogeneous_top_derivatives` and [Lower](../Curvature/Sobolev/HomogeneousConvolution/Lower.lean) proves `homogeneous_lower_derivatives` for complex scalar kernels with bounded-support L² data. [Separated](../Curvature/Sobolev/HomogeneousConvolution/Separated.lean) covers separated shells. [Summed](../Curvature/Sobolev/HomogeneousConvolution/Summed.lean) passes the unweighted top bound to the sum. |
| 201, interior Hölder step | [42.11 `st:classical-extension:annulus-higher`](../../Blueprint/part08.tex#L920-L1171) | [Holder](../Curvature/Extension/Classical/Interior/Holder.lean) proves `Curvature.Extension.Classical.Interior.interior_holder` from the shell extension bounds and the lower metric inequality. |
| 204, shell estimates | [42.12 `repair:classical-extension:theorem`](../../Blueprint/part08.tex#L1173-L1409) | [Dyadic](../Curvature/Extension/Classical/Final/Dyadic.lean) proves `Curvature.Extension.Classical.Final.AnnulusBound.dyadic`, `.transition` and `.exterior` from the all-scale estimate. `envelope_sum_sq` evaluates the prescribed series. |
| 218, approximation | [4.31 `st:fourier:ball-extension`](../../Blueprint/part01.tex#L5793-L5954) | [Approximation](../Curvature/Extension/Ball/Density/Approximation.lean) proves `ordered_approximation`, `directional_closed`, `gradient_closed` and `hessian_closed` for finite $p≥1$. [Norms](../Curvature/Extension/Ball/Density/Approximation/Norms.lean) gives `ordered_iff_cartesian` and both norm comparisons. [Density](../Curvature/Extension/Ball/Density.lean) assembles the extension. |
| 219 | [4.32 `st:fourier:morrey`](../../Blueprint/part01.tex#L5956-L6070) | [Morrey](../Curvature/Sobolev/Morrey.lean) gives `Morrey.whole`, `Morrey.on_ball`, the pointwise and supremum forms, and the explicit $d=3,p=4$ exponent. [Oscillation](../Curvature/Sobolev/Morrey/Oscillation.lean) gives the gradient-only inequality in dimension three. |
| 220 | [4.39 `sc:fourier:homogeneous-completion`](../../Blueprint/part01.tex#L6507-L6629) | [Core](../Curvature/Sobolev/Homogeneous/Core.lean) constructs the test inner product and its completion. [Extension](../Curvature/Sobolev/Homogeneous/Extension.lean) constructs `Homogeneous.J` and proves uniqueness, the bound, the gradient identity and injectivity. [Range](../Curvature/Sobolev/Homogeneous/Range.lean) identifies its exact image and transports the gradient Hilbert structure to it. |
| 223 | [4.28 `st:fourier:vector-distributions`](../../Blueprint/part01.tex#L5526-L5644) | [VectorDistribution](../Curvature/Sobolev/VectorDistribution.lean) proves the common distribution realization and closed agreement of the real and complex injections. [Basic](../Curvature/Sobolev/VectorDistribution/Basic.lean) proves the topological vector space assertions and `closed_agreement` for arbitrary continuous maps. |
| 225 | [4.36 `st:fourier:H1-L6`](../../Blueprint/part01.tex#L6300-L6318) | [Homogeneous](../Curvature/Sobolev/Homogeneous.lean) proves `Homogeneous.h1_l6` and `Homogeneous.h1_l6_of_partials`, with the same $S_3$ and both a.e. identities for the canonical representative. |
| 226 | [7.9 `st:elliptic:conventions`](../../Blueprint/part02.tex#L2971-L3078) | [Conventions](../Curvature/Elliptic/Conventions.lean) and its submodules fix the ordered arrays, graph norms, distributional equations, completion and Fourier bridges in `Curvature.Elliptic`. |
| 227 | [7.10 `st:elliptic:H1-L6`](../../Blueprint/part02.tex#L3080-L3093) | [Conventions](../Curvature/Elliptic/Conventions.lean) proves `Curvature.Elliptic.H1.l6` and `H1.six_norm`, including identification with the homogeneous class and its gradient. |
| 228 | [7.11 `sc:elliptic:X`](../../Blueprint/part02.tex#L3095-L3215) | [Space](../Curvature/Elliptic/Space.lean) gives `Curvature.Elliptic.X.complete`, `approximate_joint`, `completion`, `unique_continuous`, `essential_sup`, `sobolev`, `sup_rpow`, `sup_bound` and `convergence`. |
| 971 | [4.27 `st:fourier:duality`](../../Blueprint/part01.tex#L5471-L5524) | [Duality](../Curvature/Sobolev/Duality.lean) constructs the conjugate-linear isometry onto the complex linear dual by Riesz representation. In the scalar case `Hs.bilinearDuality` is complex linear, and `Hs.bilinearDuality_unique` identifies the unique extension of the test action. |

## Using the definitions

* Use `EuclideanSpace ℝ (Fin d)` with Borel `volume`. A measurable domain uses
  `volume.restrict Ω`. For a completed Borel measure write `μ.completion`.
  `Lp` is the a.e. quotient. `MemLp` applies to an actual representative.
  Pointwise assertions in these modules identify representatives explicitly.
* Use `TopologicalSpace.Opens` and `TestFunction Ω ℝ ⊤` on the ambient space.
  The closed test support is a compact subset of Ω. The identity
  `test_integral_eq` justifies replacing the integral over Ω by the ambient one.
  `HasWeakDeriv` includes local integrability of both fields. Its congruence
  and uniqueness theorems use a.e. equality for the restricted measure.
  `HasWeakDeriv.append` composes derivative lists. The empty list recovers
  the original class. `hasWeakDeriv_of_contDiffOn` uses integration by parts.
  The arrays `Gradient d E` carry the `PiLp 2` norm, with `gradient_norm_sq`.
* `pairing ℂ u v` means `inner ℂ v u`. The complexification uses one real
  orthonormal basis for all coordinates. Its image has an isometric `embed`,
  a contractive `realPart` and the formula `pairing_ofPair`. The test action
  is bilinear. Real data use `Complexified.memLp_embed_iff` before applying
  the complex Fourier transform.
* `Hs s d E` stores the class of $a_d^s\widehat f$ in ordinary $L^2$.
  The indexed type keeps orders distinct. The exact weight is
  $a_d(ξ)=\sqrt{1+4π^2\lVert ξ\rVert^2}$. The pinned
  [mathlib Sobolev definition](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/Analysis/Distribution/Sobolev.lean#L13-L24)
  uses a different normalization. `weight_pow_scaled` and `weight_pow_growth`
  justify the factor $2π$ by composing a temperate symbol with a linear dilation.
  The automorphism `weightEquiv` gives the Schwartz-core density proof.
* `Hs.frequency` recovers the unweighted representative. Theorems
  `Hs.existsUnique_of_frequency` and `Hs.frequency_ext` express the quotient
  property. `Hs.lower` requires `r ≤ s`, is contractive, preserves the
  Fourier class and agrees with the identity on the Schwartz core.
  `Hs.physical` requires `0 ≤ s` and uses the inverse unitary transform.
  `Hs.action` sends the completed space continuously into vector-valued
  tempered distributions with the pointwise topology. Reflection in the
  Schwartz test is essential in `Hs.action_integral` and `Hs.action_norm_le`.
* The real Sobolev space is the closed submodule `Hs.realSpace s d E`.
  Conjugating the Fourier kernel gives `fourier_conjugate`. The real-linear
  isometric involution `Hs.reflectStar` acts by conjugation after reflection.
  The average `Hs.projectReal` is contractive, takes a Schwartz map to its
  real part and fixes exactly the desired subspace. This gives
  `Hs.dense_ofRealSchwartz`. The equivalence `Hs.mem_realSpace_iff_physical`
  is restricted to nonnegative orders.

## Exact hypotheses and additional checks

The domain for 4.23–4.27 is Euclidean, with `Fin d` coordinates. The
positive-dimension constraint is `[NeZero d]` where needed, in particular
for the scalar decay integral. Several operator and multiplier formulas
also hold in dimension zero. A complex target in 4.23–4.27 is a complete
complex inner-product space, as supplied by finite dimensionality in the
text. The real-coordinate construction uses `[FiniteDimensional ℝ E]`.
The space in 4.26 is stated with a complex target. The real realization
in 4.25 and the real data in 4.23 are checked separately.

* **Plancherel.** `weakDeriv_iff_fourier` starts with two square-integrable
  classes. `exists_weak_coordinate_iff` requires only the original class
  and tests finiteness of the multiplier without the constant. Weak
  equations first extend from compact tests using `truncate_tendsto`,
  proved in every Schwartz seminorm. The frequency test argument uses
  local integrability before deducing global square integrability.
  `exists_real_derivative` projects a complex derivative and uses uniqueness
  to identify the projected derivative's image with the same class.
* **Integer weights.** `indices d m` contains exactly the multi-indices
  of total degree at most `m`. `coefficient_factorial` proves
  $b_{m,α}=m!/((m-|α|)!α!)$ and `coefficient_sum` gives $(d+1)^m$.
  `weighted_norm_sq` and `weighted_norm_bounds` work for every chosen
  family of derivatives through order `m`. The required integrability
  follows from `hasL2Partials_iff`. At order one `Hs.exists_gradient`
  constructs the tuple as one square-integrable class and `Hs.norm_one_sq`
  proves the identity with its full product norm.
* **The physical boundary order.** [OrderZero](../Curvature/Sobolev/OrderZero.lean)
  proves `Hs.zeroEquiv` and `Hs.realZeroEquiv`, including surjectivity in
  the real case. For nonnegative order `Hs.realPhysical_embed` identifies
  the embedded real class a.e. and `Hs.realPhysical_ofSchwartz` recovers the
  original real Schwartz input. `Hs.action_physical` identifies the action
  with integration against the physical field.
* **The test action at opposite orders.** `Hs.negative_action_bounds`
  uses a natural number `k` satisfying `s ≤ k`. The factor is
  $(d+1)^{k/2}c_d$, with exactly
  $c_d^2=\int(1+\lVert x\rVert)^{-2d}\,dx$. The pinned
  `integrable_one_add_norm` proves finiteness. This bypasses the
  intermediate estimate by the area of a sphere in the printed proof.
  `decaySup_bdd` justifies the real suprema in the bound.
  `Hs.action_separates` proves injectivity. `Hs.negative_duality_ofSchwartz`
  recovers the physical product integral with no conjugation.
* **Fourier embedding.** `embeddingConstant d σ` uses the full extended
  integral of the inverse weight squared. In positive dimension
  `critical_weight_not_memLp` compares the radial tail at $σ=d/2$ with
  $1/r$. Monotonicity then rules out every smaller exponent.
  `Hs.representative` and `Hs.realRepresentative` use the inverse integral
  on the same frequency class. Their $C^k$ theorems assume $s>k+d/2$.
  At each multi-index of degree at most $k$, `Hs.partial_bound` and
  `Hs.real_partial_bound` retain the constants at both $s-|α|$ and $s-k$.
  Interpolation handles zero fields and both endpoints separately.
* **Three-dimensional estimates.** The slab version of 4.17 uses
  derivatives within the closed slab and requires one compact set
  containing every spatial support. The whole-space result uses the
  ordered axes of `Domain 3` via `Grid.volume_space`. For 4.35 the
  scalar fourth-power argument gives $S_3=4/\sqrt3$. The closed annulus
  has volume $28πR^3/3$. The cutoff constant uses the actual essential
  supremum of the unscaled gradient. Under either size hypothesis,
  [the weak product rule](../Curvature/Measure/Mollifier/Product.lean)
  and [compact H¹ approximation](../Curvature/Measure/Mollifier/H1.lean)
  provide one sequence with gradients converging in $L^2$. A subsequence
  of the smoothing errors converges almost everywhere. Fatou's lemma
  applied first to the fields and then to differences with a fixed
  approximant gives both the stated factor and convergence in $L^6$.
* **Homogeneous space.** `Homogeneous.Space 𝕜 E` is the closure of the
  gradients of tests in the Hilbert space of L² tuples. Its map into
  L⁶ is isometric onto `Homogeneous.DotH1 𝕜 E` with the gradient norm.
  `Homogeneous.mem_range_iff` characterizes that image by real scalar
  weak tests, including for complex fields. For a general complex
  target use `attribute [local instance] InnerProductSpace.complexToReal`
  in the caller's section. Both scalar specializations use the original
  target norm.
* **Vector distributions.** `VectorDistribution.Space d 𝕜 E` is a
  submodule of the product over compactly supported scalar tests.
  Its compact-set bound sums the pointwise supremum norms through the
  chosen finite order. [Local](../Curvature/Sobolev/VectorDistribution/Local.lean)
  supplies `L1Loc.tendsto_iff` for the seminorms on compact sets.
  [Integral](../Curvature/Sobolev/VectorDistribution/Integral.lean)
  checks the integration map on a.e. classes. The
  [complex](../Curvature/Sobolev/VectorDistribution/Complex.lean)
  injection is faithful on compact tests by Schwartz density.
  The [real](../Curvature/Sobolev/VectorDistribution/Real.lean) action
  commutes with the real inclusion first on the real Schwartz core
  and then by density at all orders. Decomposing a complex test into
  its real and imaginary parts gives injectivity on real tests.
* **Morrey's estimate.** The polar formula and the line segment estimate
  yield the average deviation bound with coefficient $R^d/d$. The
  exponents use `Real.conjExponent p` and the formulas of 4.32.
  [Weak](../Curvature/Sobolev/Morrey/Weak.lean) uses smooth mollifications
  directly since no compact support is needed for the smooth bounds.
  An a.e. convergent subsequence identifies the pointwise limit.
  The ball theorem uses the standard cutoff and the same extension in
  both estimates. `Morrey.Bounds.combined` converts its two sizes to
  the bound by $M_1N_{1,p}$.
* **Cartesian derivatives.** In [WeightedEmbedding](../Curvature/Sobolev/WeightedEmbedding.lean)
  the namespace is `Curvature.Weighted`. For any nonnegative integer $m$,
  `MemSobolev.exists_realSpace` constructs the Fourier class of a whole-space
  Cartesian Sobolev field and bounds its squared norm between the Cartesian
  square sum and $4^m$ times that sum. At order two
  `MemSobolev.exists_continuous_two` gives a continuous version with
  pointwise bound $4c_{3,2}$ times the Cartesian norm, independent of the
  real target dimension.
* **Homogeneous convolution.** For gain one or two the input may vanish
  only almost everywhere outside a ball. [Local](../Curvature/Sobolev/HomogeneousConvolution/Local.lean)
  proves local L² convergence and absolute convergence almost everywhere,
  using [Young's estimate](../Curvature/Extension/Radial/Young.lean).
  [Multiplier](../Curvature/Sobolev/HomogeneousConvolution/Multiplier.lean)
  bounds the dyadic series by telescoping the differences of $t/(1+t)$.
  At gain two the extra cutoff derivative is dominated on every ball
  by a multiple of $\lVert K(x)\rVert/\lVert x\rVert$.
  [LowerDerivative](../Curvature/Sobolev/HomogeneousConvolution/LowerDerivative.lean)
  passes to the limit in local L¹. The weighted shell summation for
  unbounded support and the array estimates lie outside these modules.

## Interior and dyadic applications

The [interior Hölder proof](../Curvature/Extension/Classical/Interior/Holder.lean)
uses the control hypotheses in [Interior.Basic](../Curvature/Extension/Classical/Interior/Basic.lean).
For each fixed direction tuple, the two weighted bounds give an L⁶
bound for that derivative on the neighbourhood where its extension
agrees. The same holds for each of the three derivatives one order
higher. Morrey's ball estimate at $p=6$ gives a pointwise bound on a
smaller neighbourhood. The trace projection is smooth on a compact
convex set of metric values satisfying the given quadratic lower bound.
Each positive-order chain rule term retains a factor of the small data
size. A segment estimate for nearby points and two pointwise bounds
for more distant pairs then give the claimed Hölder size.

The [dyadic application](../Curvature/Extension/Classical/Final/Dyadic.lean)
starts from `AnnulusBound` for every real scale at least four. It uses
the exact identity $\sum_{j\ge 3}e_j^2=\delta^2/4$. The scale four
estimate controls the transition shell with no increase of the constant.
For exterior derivatives the scale $1+\lVert x\rVert$ is held fixed
during differentiation, and `inverse_weight_bound` gives the majorant
with factor $(1+4π^2)c_{3,2}$.

## Elliptic space conventions

In `Curvature.Elliptic`, the target `Form V` has three ordered entries,
and `Hessian V` is `Form (Form V)`. The identity `weak_hessian_eq`
identifies the ordered weak Hessian with the weak gradient of the first
derivative tuple. The first index is the outer derivative. In
[Equations](../Curvature/Elliptic/Conventions/Equations.lean) the
coefficient matrix is measured entrywise on the open domain, and local
integrability is required for every individual product.
`divergence_identity_iff` checks the signs when the matrix is the identity.

[Spaces](../Curvature/Elliptic/Conventions/Spaces.lean) uses closed
derivative graphs inside `WithLp 1` products. This gives the prescribed
sum over derivative orders. Within each order the Hilbert tuple norm
counts all entries. At order two both mixed entries occur.
[Integer](../Curvature/Elliptic/Conventions/Integer.lean) checks agreement
of these sets with the Fourier classes for both scalar fields.

The [density argument](../Curvature/Elliptic/Space/Density.lean) truncates
the weak field, differentiating the physical cutoff twice. The second
cutoff derivative has L³ norm equal to the unit-scale norm divided by
the radius. Mollifying the compact truncations gives one sequence
converging in both derivative norms and in L⁶.
[Fourier](../Curvature/Elliptic/Space/Fourier.lean) evaluates the two
ordered Fourier multipliers. The two radial integrals are $4πR$ and
$4π/R$. [Pointwise](../Curvature/Elliptic/Space/Pointwise.lean) adds
a positive tolerance to the two derivative sizes before optimizing the
radius, so the estimate also covers zero sizes. The
[representative](../Curvature/Elliptic/Space/Representative.lean) is a
continuous linear map into $C_0$ with the uniform norm. Its almost
everywhere agreement with the original L⁶ class follows by extracting a
subsequence from the same smooth approximants. `X.coreEquiv` identifies
tests with their image carrying the X norm. `X.completion` supplies
a linear isometric equivalence from the completion of that image to X,
agreeing on every test.

## The geometric energy space

[Sections](../Curvature/Hilbert/Sections.lean) treats a measurable
section as a function taking values in the actual fibre at each point.
The [a.e. quotient](../Curvature/Hilbert/SectionL2.lean) is transported
to Euclidean L² by a measurable orthonormal frame. This equivalence
preserves the integral pairing and is independent of the choice of
frame via the change-of-frame map. Rank zero gives a subsingleton.

[EnergySpace](../Curvature/Hilbert/EnergyClosure.lean) uses the closure
of the graph of the differential on the tests. The Sobolev inequality
bounds the first projection by the second. To obtain an actual space of
L⁶ values, [local weak tests](../Curvature/Hilbert/ManifoldEnergy/Weak.lean)
prove that a fixed first projection determines the differential.
[ManifoldEnergy](../Curvature/Hilbert/ManifoldEnergy.lean) represents
the gradient in measurable tangent coordinates and lowers with the
metric for the cotangent representative. Both truncations have
the strict indicators of Lemma 6.13. In particular no derivative is
assigned by choosing a value for a step function at the threshold.

[Slice energy](../Curvature/Wave/SobolevEnergy.lean) uses real Sobolev
classes, the physical L² inclusion and the weak spatial derivative.
The optional self-adjoint operator has compatible actions on H¹ and
L². [Frequency projection](../Curvature/Wave/Projection.lean) supplies
both actions and the gain and tail estimates.

## Newton potentials and localization

For [Newton potentials](../Curvature/Analysis/CalderonZygmund/Newton.lean),
the first derivatives and the Hessian entries are in L² by the same
inverse-square tail bound, applied to the data and its first
derivatives. The Fourier derivative identities can then be applied to
the gradient. Symmetry and the trace identity determine every Hessian
entry off the frequency origin. The potential itself need not lie
in L². [Interpolation](../Curvature/Analysis/CalderonZygmund/Interpolation.lean)
and the rotation formula lead to [the strong extensions](../Curvature/Analysis/CalderonZygmund/Strong.lean).
Their agreement on common inputs matters when passing to an almost
everywhere subsequence of the L² iterates.

[Freezing](../Curvature/Analysis/CalderonZygmund/Frozen.lean) uses the
spectral bounds for a single matrix and the exact Jacobian factors.
The [cutoff estimate](../Curvature/Analysis/CalderonZygmund/CutoffStep.lean)
controls the full ordered weak Hessian for real and complex scalar
inputs. The [iteration](../Curvature/Analysis/CalderonZygmund/Iteration.lean)
contracts in L² and gives a uniform Lᵖ bound before passage to the
limit. The input Hessian is only required to be locally in L².

## Flat sources and fixed chart constants

[The flat operators](../Curvature/Elliptic/Flat/Source.lean) for a curl
free field with a prescribed divergence are defined on test functions
by the gradient of the Newton potential and extended by density. The
extension from L² to L² and the one from $L^{6/5}$ to L² are separate
declarations. Their irreducible definitions avoid unfolding `extendOfNorm`
and the exponents. [The inverse](../Curvature/Elliptic/Flat/Inverse.lean)
iterates the coefficient error simultaneously in two exponents.

[The chart estimate](../Curvature/Elliptic/ScalarChart/Inverse.lean)
of [Lemma 35.10](../../Blueprint/part07.tex#L1312-L1393) fixes `κ₀` and `C₀` once, before any metric or function.
The proof by contradiction uses a sequence of metrics with coefficient
errors that tend to zero. Compactness on balls and the decay of the
gradient outside give the limit. Callers use `Inverse.Small` and
`Inverse.estimate` and never see the sequence.

[Slices of functions with values in a Sobolev space](../Curvature/Bochner/Slices.lean) are measurable because the space is a measurable subset of L².
This replaces the truncations of the Fourier transform.
