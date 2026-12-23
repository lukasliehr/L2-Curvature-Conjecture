# Measures and representatives

The measure is an explicit `Measure X` at each use. Keep coordinates, geometric
volume, and measures on a face as separate arguments. The declarations below
are in the `Curvature` namespace. The ledger records the correspondence to TeX.

## Representatives

[Part 1, Section 3](../../part01.tex#L3268) distinguishes an a.e. class from
a value at a point. Use `MemLp f p μ` to record a.e. strong measurability and
finiteness of `eLpNorm f p μ`. Use `hf.toLp f` to form the class and
`Lp.norm_toLp` to compute its real norm. The representative of a class
agrees with the given function almost everywhere. Any assertion about a
particular point, including a cap, needs its own representative or trace.

* [Holder](../Curvature/Measure/Holder.lean) proves Lemma 7.2. The hypothesis
  `p⁻¹ + q⁻¹ = r⁻¹` uses `ℝ≥0∞`, so both infinite exponents are allowed.
  The dominated estimate first bounds the extended seminorm. The product
  of finite norms gives the finite upper bound needed by `ENNReal.toReal_mono`.
* [Representative](../Curvature/Measure/Representative.lean) proves Lemmas
  19.19 and 80.9. The predicate `NullMeasurable f μ` expresses measurability
  on the completion. For a second-countable Borel target one can choose an
  originally measurable version. Separate theorems impose nonnegativity or
  a norm bound at **every** point, even when the essential bound is zero.
* [Completion](../Curvature/Measure/Completion.lean) proves the representative
  and integral claims of Lemma 4.14. For a nonseparable target the completed
  a.e. strong measurability witness supplies an a.e. separable range.
  The identity pushes the completion to the original measure, allowing
  transfer of the Bochner integral of the same selected representative.
  Use `measurePreserving_completion` for coordinate changes on both completions.
* [Substitution](../Curvature/Measure/Substitution.lean) proves Lemma 10.9.
  The inverse chart sends arbitrary null subsets to null sets. Pullback
  therefore respects a.e. equality. The nonnegative integral identity
  uses the completions of the two restricted measures and the ordinary
  derivative only on the open source.
  [GeometryBackground](../Curvature/Measure/GeometryBackground.lean)
  treats Bochner integrals on those same completions, including complex
  integrands and both directions of the integrability equivalence.

## Products, volumes and cuts

[ProductVolume](../Curvature/Measure/ProductVolume.lean) finishes Lemma 4.14.
The Euclidean factors use `EuclideanSpace ℝ (Fin n)`. In product coordinates
`(volume.restrict I).prod ν` is the measure for a time window `I` and a fixed
spatial measure `ν`. Restricting time to an empty set or a singleton gives
zero, even if `ν` is infinite. An initial atom must be supplied separately.
An a.e. identity for the product gives a section identity for almost every
time. Applying it at a designated time requires additional evidence.

[ChartDensity](../Curvature/Measure/ChartDensity.lean) implements Lemma 19.22
and Proposition 30.9. For a parametrization `X` on a Borel set `A`,
`DensityChart.localMeasure` first uses `volume.comap Subtype.val` on
the subtype `A`, applies the weight via `withDensity`, and pushes forward
by the restricted map. [Gluing](../Curvature/Measure/ChartDensity/Glue.lean)
uses a countable subcover and assigns each point to the first chart
containing it. Agreement on overlaps recovers all original chart values.

For `hg : SmoothMetric I g` the geometric measure is `hg.volumeMeasure b`,
where `b` is an orthonormal basis of the Euclidean model, for example
`EuclideanSpace.basisFun (Fin d) ℝ`. The weight is `√|det G|`.
The [basis independence theorem](../Curvature/Measure/ChartDensity/Euclidean.lean)
also verifies the exact normalization for a Euclidean metric. A
`MetricCoordinates I M` chart may be C¹. Its `paramD` acts on the entire
model vector space at every valid coordinate, including a face. Use
`hg.volumeMeasure_restrict b X` for the chart measure, and
`hg.lintegral_volumeMeasure_cover b` for a countable covering.
For a smooth embedding use [the pullback](../Curvature/Measure/ChartDensity/Embedding.lean)
in both tensor slots. Nondegeneracy of this restriction is separate
for an indefinite metric. A positive ambient metric gives it automatically.
For an [affine slice](../Curvature/Measure/ChartDensity/Slice.lean)
`hS : IsEmbeddedSlice N E S`, use `letI := hS.charted` and
`letI := hS.manifold` to install the submanifold structure on the subtype.
`hS.induced_in_slice` identifies the same pullback with the components
in the free coordinate directions.

[Divergence](../Curvature/Measure/Divergence.lean) proves the integration
by parts formula for a C¹ test and a C¹ field when only the intersection
of their supports is compact. In each chart the contraction of the
Christoffel symbols is the derivative of the logarithm of the density.
A finite smooth partition localizes the scalar test to the charts.
The [vector tensor identification](../Curvature/Tensor/Vector.lean)
computes the same divergence by contraction of the covariant derivative.

A positive a.e. measurable weight gives the same null sets by
`withDensity_absolutelyContinuous` and `withDensity_absolutelyContinuous'`.
This comparison applies to arbitrary subsets of null sets. In a transported
face chart the weight for `ν_t` is the section area density, and `ν_L` has the
additional lapse factor. Both measures charge each individual time face
with zero mass. A value of an ambient a.e. class along a fixed null
hypersurface cannot be inferred by restricting its representative.
[Coarea](../Curvature/Measure/Coarea.lean) contains the conventions in
Definition 30.6. For a complex section integral,
`Coarea.finiteSections` is the measurable set of parameters with finite
absolute integral. `Coarea.sectionIntegral` assigns zero on its complement.
The complement is null once the nonnegative disintegration is proved and
the original complex function is integrable. The coarea identities follow in
[Coarea and temporal slabs](#coarea-and-temporal-slabs).

## Spherical surface measure

[Polar](../Curvature/Measure/Polar.lean) proves the cone and total mass
formulas, the dimension-one counting rule, and the polar pushforward
in Lemma 4.15. The source is the positive radial ray times the unit sphere.
The radial measure is `Measure.volumeIoiPow (finrank ℝ E - 1)` and the
angular measure is `(volume : Measure E).toSphere`.

[PolarJacobian](../Curvature/Measure/PolarJacobian.lean) proves that the
absolute cone determinant equals the radial power times the square root
of the Gram determinant. [PolarChart](../Curvature/Measure/PolarChart.lean)
integrates over the precise Borel preimage inside the chart domain.
[Surface](../Curvature/Measure/Surface.lean) proves uniqueness from all
regular chart formulas using two stereographic charts with antipodal poles.

The [round arc lemmas](../Curvature/Angular/Arc.lean) use the differential
of the inclusion to identify tangent vectors with vectors in the ambient
orthogonal plane. `Curvature.Angular.tangentIncl` supplies the metric for
the [inverse](../Curvature/Angular/Arc/Inverse.lean) and
[chord](../Curvature/Angular/Arc/Chords.lean) estimates. The sign of a
chosen frame plays no role in the Gram determinant.

## Euclidean changes of variables

| TeX label | Lean module and entry points |
| --- | --- |
| `st:xb-004:affine-volume` | [Affine](../Curvature/Measure/Affine.lean) provides `affine_pushforward`, `affine_lintegral` and `affine_integrable`. The pushforward factor is the reciprocal absolute determinant. |
| `st:xb-004:completed-products` | [CompletedProducts](../Curvature/Measure/CompletedProducts.lean) provides `measurable_completed_product`, `measurePreserving_completed_product` and `completed_product_representative`. Only the stated inclusion of σ-algebras is used. |
| `st:fm011-1:polar` | [PolarIntegral](../Curvature/Measure/PolarIntegral.lean) provides `measurePreserving_polar_three`, `lintegral_polar_three`, `integral_polar_three` and `polar_preimage_null` with `Angular.σ` of total mass `4π`. |
| `st:xb-012:affine-volume` | [Dilation](../Curvature/Measure/Dilation.lean) provides `dilation_image`, `dilation_map_restrict`, `dilation_lintegral` and `dilation_integral`, each also with suffix `_completion`. `scaled_null` transports null sets both ways. |
| `st:xb-059:completion-integrals` | [NormalizedData](../Curvature/Measure/NormalizedData.lean) provides `completion_integrals` for arbitrary original measures. |
| `st:fd059-1:background` | [NormalizedData](../Curvature/Measure/NormalizedData.lean) provides `NormalizedData.compactness`, `volume_properties`, `null_filter` and `continuous_eq_of_ae_eq` in the same namespace. |
| `st:xb-067:length-triangle` | [LengthTriangle](../Curvature/Measure/LengthTriangle.lean) provides `length_triangle` and `length_norm_formula` through the endpoint at infinity. `eLpNorm_tsum_le_tsum` bounds an a.e. convergent series by the sum of its extended norms. |

For the collar estimate in `sc:extension:all-orders`,
[PolarCollar](../Curvature/Measure/PolarCollar.lean) gives
`Extension.Ball.collar_lintegral_le` with factor `4 / B` for the
reflected exterior region, and `Extension.Ball.unit_sphere_null`.
These two facts supply the geometric integration step in Theorem 24.7.

## Parameter integrals and Sobolev approximation

[ParameterDerivatives](../Curvature/Measure/ParameterDerivatives.lean)
proves `st:fe004-1:parameter-derivatives` as `Fourier.parameter_derivatives`.
Each multi-index has its own integrable majorant. The proof first obtains
line derivatives, assembles their continuous differential and then
iterates, including order zero.

[Mollifier](../Curvature/Measure/Mollifier.lean) collects
`sc:fourier:density`. Within `Curvature.Sobolev` the entry points are

| Item | Statements |
| --- | --- |
| (a), (b) | `exists_test_approximation` and `tendsto_translate`, each also with suffix `_completion`. |
| (c) | `Mollifier.contDiff_convolve`, `directional_convolve`, `convolve_support`, `tendsto_convolve` and `tendsto_convolve_completion` in the same namespace. Support uses the essential support of the input class. |
| (d) | `Mollifier.weak_derivative_interior` states the strict distance condition using extended distance so that the empty complement is allowed. `Mollifier.weak_derivative` handles every finite list of directions. |
| (e) | `HasWeakDeriv.mul_cutoff` and `HasWeakGradient.mul_cutoff` require smoothness of the scalar coefficient only in the open domain. |
| (f) | `Mollifier.tendsto_integral_convolve` gives convergence of the local norm integral on any compact set. |

[H1](../Curvature/Measure/Mollifier/H1.lean) uses one radius for both
the field and its Euclidean gradient array in
`Sobolev.exists_compact_H1_approximation`.
[BallsDensity](../Curvature/Measure/BallsDensity.lean) proves
`st:fourier:balls-density` as `Sobolev.HasWeakDeriv.integral_eq_zero` and
`Sobolev.balls_density`. The latter constructs a single sequence of smooth
functions for the sum over all multi-indices through order `k`. It mollifies
the zero extensions and evaluates at contracted points. The resulting
kernel has closed support inside the original open ball at each point
where the derivative identity is used. This order of operations needs no
boundary values. `Sobolev.hasWeakPartial_of_contDiffOn` identifies the
classical partials of each approximant with its weak derivatives.

## Euclidean comparison of length distances

[EuclideanComparison](../Curvature/Geometry/EuclideanComparison.lean)
proves `st:fm132-1:metric-comparison` as
`IsRiemannian.metric_comparison`. The lower bound is proved first for
each closed path piece and then for every finite admissible subdivision.
The upper bound uses a straight segment. The completeness conclusion
specifies the uniform structure of the metric defined by the path
infimum, while convergence in the atlas topology follows from the
existing metric topology identity.

## Weak calculus and the elliptic background

| TeX label | Lean module and entry points |
| --- | --- |
| `st:xb-007:interval-calculus` | [Interval](../Curvature/Calculus/Interval.lean) gives `Time.interval_integrable`, `interval_linear`, `interval_primitive`, `interval_increment`, `interval_increment_derivWithin` and `interval_same` in the same namespace. The integral uses the zero extension and the primitive has an arbitrary base point. |
| `st:fm007-1:smooth-limits` | [SmoothLimits](../Curvature/Calculus/SmoothLimits.lean) gives `smooth_limits` and `smooth_limits_of_derivatives`. The open neighbourhood may depend on the derivative order and the point. |
| `st:fm007-1:power-series` | [PowerSeries](../Curvature/Calculus/PowerSeries.lean) gives `PowerSeries.smooth_series` and `uniform_derivatives`. [Powers](../Curvature/Calculus/PowerSeries/Powers.lean) gives `iteratedFDeriv_power`, `norm_iteratedFDeriv_power` and `iteratedFDeriv_power_zero`. Embeddings index labelled positions in noncommutative products. |
| `st:fm007-1:cutoff` | [Cutoff](../Curvature/Calculus/Cutoff.lean) gives `smooth_compact_cutoff`, including empty sets and dimension zero. |
| `st:xb-007:substitution` | [Diffeomorphism](../Curvature/Measure/Diffeomorphism.lean) gives `diffeomorphism_substitution` on both completed restrictions. |
| `st:xb-011:threshold`, `st:xb-011:power-tail`, `st:xb-011:mixed-partials` | [PowerBounds](../Curvature/Measure/PowerBounds.lean) gives `power_threshold`, `power_tail`, `inverse_square_tail` and `mixed_coordinate_partials`, with actual line derivatives. |
| `st:xb-011:dense-extension` | [Operators](../Curvature/Sobolev/Operators.lean) gives `Sobolev.extension_of_dense_submodule`, with equality of norms and uniqueness of the extension. |
| `st:fm013-1:spectral-bounds` | [SpectralBounds](../Curvature/Measure/SpectralBounds.lean) gives `spectral_expansion`, `spectral_bounds` and `inverse_eigenvalues` in the original eigenbasis. |
| `st:fm011-1:borel`, `st:fm011-1:test-convolution` | [TestConvolution](../Curvature/Measure/TestConvolution.lean) gives `Sobolev.euclidean_borel_representative`, `test_convolution` and `test_convolution_partial`. The latter starts with a Lebesgue measurable kernel and local integrability of its norm. |
| `st:elliptic:background` | [Elliptic background](../Curvature/Elliptic/Background.lean) lists the shared proofs by item. The three submodules supply the Fourier, integration, matrix and calculus applications. |

## Application to extension across spheres

[Density](../Curvature/Extension/Ball/Density.lean) gives
`Extension.Ball.Density.Cutoff.ball_extension` for
`st:fourier:ball-extension`. One linear map on Lᵖ respects every
ordered derivative space through order two. Its constants are
`Cutoff.M₀`, `Cutoff.M₁` and `Cutoff.M₂`. The scaled reflections use
the same measure estimate for all real slopes from one to two.
The ordered gradient and Hessian control the multi-index norm in
both directions. The first-derivative matching across the inner sphere
and the Lipschitz bound on the derivative give the weak Hessian,
including the seam. The density argument also covers the exponent one.

The following files supply steps of longer results, each identified
by its calling label.

* For `sc:ce-radial:momentum-right-inverse`, [Testing](../Curvature/Extension/Radial/RightInverse/Testing.lean)
  proves the scalar and vector kernel identities against compact
  adjoint tests for the full weighted class, `K₂_weighted_test` and
  `K₁_weighted_test`. Direct Fubini is justified by estimating the
  distant part using the square-integrable inverse-square weight.
* For `st:classical-extension:smooth`, [Weak](../Curvature/Extension/Classical/Boundary/Weak.lean)
  proves `translation_pair` and `translation_correction`. They transport
  derivatives of the Banach-space paths to weak derivatives on all of
  Euclidean space and fix smooth representatives independent of order.
  [Source](../Curvature/Extension/Classical/Boundary/Weak/Source.lean)
  verifies smoothness of the classical source and constraint expressions.
* For `st:classical-extension:annulus-higher`, [Shells](../Curvature/Extension/Classical/Interior/Shells.lean)
  supplies nested shells, the two cutoff families, their separation and
  all-order derivative bounds. Each is a regularized indicator at a fixed
  fraction of the interpolation width. [LocalKernel](../Curvature/Extension/Classical/Interior/LocalKernel.lean)
  proves `kernel_local_integrable`, `kernel_local_smooth`,
  `kernel_local_derivative` and `kernel_add`.
* For `repair:classical-extension:theorem`, item (3), [Tame](../Curvature/Extension/Classical/Final/Tame.lean)
  proves `tame_bound`. Splitting each word after at most m extra
  derivatives gives the two low-space bounds on the ball of radius
  three. The exterior bound uses the same scale-independent majorant
  for every derivative. The theorem includes m equal to zero.

## Extended seminorms and radial tails

[ExtendedHolder](../Curvature/Measure/ExtendedHolder.lean) gives
`extended_holder` for `st:common:extended-holder`, including zero or
infinite exponents and an infinite scaling factor.
`holder_extended_real` and `holder_extended_endpoint` give the
finite-norm conclusions of `st:xb-011:holder`.
The [Calderón–Zygmund background](../Curvature/Elliptic/CZBackground.lean)
maps `st:cz-a:background` by item, including the direction of Tonelli
that needs s-finiteness of just the inner measure.

[BallVolume](../Curvature/Measure/BallVolume.lean) computes Borel and
completed ball volumes at every real radius in dimensions two and three.
[RadialTail](../Curvature/Measure/RadialTail.lean) gives `radial_tail` for
`st:fm011-1:radial-tail`. The indicator of the closed ray reduces the
radial density to the inverse square, retaining its exact integral.

## Interior Hessian estimates

[DifferenceQuotient](../Curvature/Elliptic/DifferenceQuotient.lean)
starts the proof of `st:cz-b:difference-quotient` (Lemma 11.30).
In `Curvature.Elliptic.DifferenceQuotient`, `smooth_estimate` gives the
ordered Hessian estimate with the stated constant. The proof completes
the square pointwise and cancels the integrated residual using two
integrations by parts. `hessian_limit` transfers this estimate along a
sequence for which both the gradient and flux divergence converge in L².
`interior_of_commutator` constructs that sequence from the local weak
equation assuming L² convergence of the specified flux commutator to zero.
`constant_commutator` proves that term vanishes identically for constant
coefficients. `constant_interior` gives both ordered and multi-index H²
membership on the chosen plateau in this case.

The [commutator](../Curvature/Elliptic/DifferenceQuotient/Commutator.lean) converges for variable coefficients as well. The local
estimates are glued to weak second derivatives on the whole domain in
[local_hessian](../Curvature/Elliptic/DifferenceQuotient/LocalHessian.lean), which is the full lemma.

## Coarea and temporal slabs

[Adapted charts](../Curvature/Measure/Coarea/FoliationChart.lean) split
the submersion differential by continuous linear coordinates. The
restriction to a level gives a smooth embedded slice and the free
directions span its tangent space. The block elimination identity
identifies the Jacobian without requiring the normal coordinates to
be orthogonal. [Polar integration](../Curvature/Measure/Coarea/Polar.lean)
uses the induced sphere metric and its mass of 4π.

[Temporal coarea](../Curvature/Measure/Coarea/Temporal.lean) uses
ordinary C¹ inverse coordinates for disintegration. Chart measures,
slice volumes and the positive lapse relate the joint measure to the
absolute spacetime volume. Keep the distinction between an empty slice
and an included endpoint of spacetime. The former carries the zero
measure. The latter can have nonzero induced volume while having zero
ambient measure. See the [time convention](temporal.md).

## Product classes and rearrangement

[The product isometry](../Curvature/Fourier/ProductL2.lean) takes the
class of a jointly measurable function to its family of slice classes.
For the reverse construction almost everywhere strong measurability of
the family already gives a joint representative. Square integrability
enters the norm identity. For completed measures, the source of the
isometry uses the completion of the full product.

[Rearrangement](../Curvature/Analysis/Lorentz.lean) uses extended
nonnegative values. In [the slab convention](../../part18.tex#L8819-L8833)
test strict distribution inequalities at nonnegative rational levels
to obtain a jointly measurable rearrangement. Integrating in the
rearrangement variable then gives measurability of the time-dependent
Lorentz norm, including infinite values. The proof in the blueprint
no longer needs an extra assertion in Lemma 31.17.

[Mixed slab sizes](../Curvature/Cartan/MixedNorms.lean) use the Borel
family of slice measures pushed to spacetime. The integrated measure
has exactly the same null sets as the volume weighted by the lapse.
Consequently two versions of a mask and its finite magnitude agree
almost everywhere on almost every slice. One exceptional time set
works for every exponent. For the essential supremum, an upper ray
is detected by positive measure of the corresponding strict superlevel.
For the Lorentz norms, [rational levels](../Curvature/Analysis/Lorentz/Slices.lean)
give the Borel rearrangement used in the revised slab proof.

## Null hypersurfaces

[Normalized insertion](../Curvature/Bel/Boundary.lean) constructs the
measure for a null normal L, independently of the continuous vector
used to pair to minus one with L. Scaling L by a positive function
divides the measure by the same function. The time chart factors
the density as lapse times the area of the section. The parametrized
Tonelli formula remains valid with infinite integrals.
[Optical sheets](../Curvature/Measure/Coarea/NullMeasures.lean) and
[embedded faces](../Curvature/Atoms/FaceMeasure.lean) retain the
actual endpoint sections and zero hypersurface mass for each single
time. For differentiation along a null face use the positive form
pulled back by spatial projection along T. The lifted generator and
an orthonormal section basis are orthonormal for that form. See the
[proof in Part 7](../../part07.tex#L2752-L2777).

## Fixed phases and their cuts

For a fixed direction and level, [section transport](../Curvature/Registration/Family/Measures/Transfer.lean)
identifies the two induced area measures using the chart columns on
that section. An almost-everywhere identity in the level parameter
would leave the actual flux supremum uncontrolled. The two clock
endpoints carry zero face measure. The
[retained time masks](../Curvature/Registration/UnitAtoms/Faces.lean)
therefore have the same restricted measures, even for empty and
singleton cuts. The [unweighted measure](../Curvature/Registration/Family/Member/Flux.lean)
uses the section area against time. Its comparison with the
lapse-weighted measure uses the lower lapse bound before restriction.

[Contraction of an atom](../Curvature/Regional/Atoms.lean) uses the
real part of each complex scalar class and its bounded real column
map. All four columns use the same radial profile and the same mask.
Sum them inside the integral before estimating the norm so that
the face test acts on the entire null covector. The
[revised proof](../../part18.tex#L7030-L7114) keeps the factor
2√2π and covers zero coefficient cost and zero face bound.

## Densities in global coordinates

[Coordinate density](../Curvature/Measure/CoordinateDensity.lean) treats a
diffeomorphism from Euclidean space whose pulled-back metric lies
between two multiples of the Euclidean one. The same constants bound
the density, the inverse form and all scalar norms in both directions.
Covectors may be real or complex. `differentialLength` is the metric
length of a scalar differential and equals the square sum in every
orthonormal frame.

[Product divergence](../Curvature/Measure/ProductDivergence.lean) allows
an arbitrary smooth positive metric up to the faces of a product. The
face terms use the outward unit normals and the induced areas. The
identity $\sqrt{\det h}=nJ$ comes from the cofactor formula, so the
normal need not be the coordinate direction.

[The normal product of a maximal slab](../Curvature/Geometry/MaximalSlab/NormalProduct.lean)
is based at any leaf. Maximality is equivalent on the leaf and in the
labels, so the flow maps preserve the leaf volumes.

## Localization and half-spaces

[Finite localization](../Curvature/Measure/Coarea/Localization.lean) gives a partition of
unity near a compact set with supports in charts, also with boundary, and
an increasing sequence of tests for the indicator of an open set.
[The coordinate flux](../Curvature/Measure/Coarea/HalfSpaceFlux.lean) treats the full
line and both half-lines together through `HalfLine`. The normal component is
integrated by the fundamental theorem of calculus, the others by translation
invariance. Compact support is only needed on the half-space.

## Divergence with caps and null transport

[Flat charts](../Curvature/Measure/Coarea/SlabDivergence/Flat.lean) of a clock turn the slices
into level sets of the first coordinate, also at the two caps. Fields need only a local C¹
extension across a cap, see `IsC1Field`. [The slab theorem](../Curvature/Measure/Coarea/SlabDivergence/Slab.lean)
has the cap densities with the inverse lapse and holds for real and complex sections on both
measures. The complex versions integrate the two real parts separately, so no
integrability is assumed for the product of a section with a divergence.

[Null adjoints](../Curvature/Measure/Coarea/NullTransport/Adjoint.lean) come from the same theorem.
The divergence of the generator is the trace of the null second form, and
[area densities](../Curvature/Measure/Coarea/NullTransport/Charts.lean) are transported along section flows
that only have to be immersions. [Spatial adjoints](../Curvature/Measure/Coarea/SlabDivergence/Spatial.lean)
hold on the whole slab for pairs whose supports meet in a compact set. The slice divergence is the
intrinsic one, because [the induced connection](../Curvature/Measure/Coarea/SlabDivergence/Immersion.lean)
pairs with tangent vectors as the ambient connection does.

## Coarea with values in tensors

[The tensor coarea bounds](../Curvature/Aggregation/TensorCoarea/Main.lean) hold for any Borel set of directions and times on
[a slab with a level function](../Curvature/Aggregation/TensorCoarea/Slab.lean). The kernel of the levels is tested with
Schur's lemma, and the bundle of tensors enters only through its fibre norms. The version for a phase and the one with
the observer norm are special cases.

[Product sections](../Curvature/Measure/Kernels/ProductSections.lean) have a measurable norm and a Borel version of the integral which is
zero where the norm is infinite. [The Hessian of a function](../Curvature/Optical/HessianProjection/Projection.lean) on a submanifold is the
projected ambient derivative, also for a submanifold with boundary with local extensions of the inclusion.
