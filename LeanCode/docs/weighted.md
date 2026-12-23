# Weighted Sobolev spaces

These [rows of the ledger](../ledger.tsv) live in the
`Curvature.Weighted` namespace. The implementation uses the real and
complex Euclidean arrays from mathlib and the project's
[weak derivative conventions](sobolev.md).

| Order | TeX unit | Lean modules and principal declarations |
|---|---|---|
| 137 | [5.2 `st:xb-005:holder`](../../Blueprint/part01.tex#L7540-L7572) | [Holder](../Curvature/Weighted/Holder.lean) gives `size`, `size_product_le`, `finite_holder` and `size_enorm`. The bound for an a.e. dominated length follows from monotonicity. |
| 138 | [5.6 `st:fm005-1:cutoffs`](../../Blueprint/part01.tex#L7631-L7656) | [Cutoff](../Curvature/Weighted/Cutoff.lean) proves `unit_cutoff` using the existing [Sobolev cutoff](../Curvature/Sobolev/Cutoff.lean). The annular construction `annular_cutoff` leaves a margin at each boundary. |
| 139 | [5.11 `st:weighted:partition`](../../Blueprint/part01.tex#L7963-L7971) | [Cutoff](../Curvature/Weighted/Cutoff.lean) fixes `θ`, then defines `truncation` and `dyadicTruncation`. The support and plateau bounds in `truncation_properties` hold at every positive scale. |
| 144 | [5.8 `st:weighted:spaces`](../../Blueprint/part01.tex#L7698-L7798) | [Basic](../Curvature/Weighted/Basic.lean), [Spaces](../Curvature/Weighted/Spaces.lean), [Components](../Curvature/Weighted/Components.lean), [Ordered](../Curvature/Weighted/Ordered.lean), [Special](../Curvature/Weighted/Special.lean) and [Identification](../Curvature/Weighted/Identification.lean) implement the five items below. |
| 145 | [5.3 `st:fm005-1:sum-bounds`](../../Blueprint/part01.tex#L7574-L7591) | [Sums](../Curvature/Weighted/Sums.lean) proves `norm_sum_sq` for `Fin N`, including an empty sum, and `sequence_bounds` with summability of both derived series. |
| 147 | [5.1 `st:weighted:background`](../../Blueprint/part01.tex#L7401-L7538) | [Background](../Curvature/Weighted/Background.lean) and [Background.Volume](../Curvature/Weighted/Background/Volume.lean) cover the analysis and measure facts listed below. |
| 148 | [5.12 `st:weighted:complete`](../../Blueprint/part01.tex#L7973-L8015) | [Tests](../Curvature/Weighted/Tests.lean), [Classes](../Curvature/Weighted/Classes.lean), [Complete](../Curvature/Weighted/Complete.lean), [Identification](../Curvature/Weighted/Identification.lean) and [Hilbert](../Curvature/Weighted/Hilbert.lean) prove the closed graph description, the class identification and the local convergence theorem. |

## Definitions and conventions

1. `X` is `EuclideanSpace ℝ (Fin 3)`. The functions `ball`, `exterior`,
   `weight` and `factor` use the physical radius, with
   $w(x)=\sqrt{1+\|x\|^2}$ and $p_\alpha=|\alpha|-\delta-3/2$.
2. `Region` denotes open subsets of `X`. The measure `vol Ω` restricts
   Borel volume to the actual domain. Total representatives can be changed
   outside it. `LocalL2.iff_square` gives the compact-set test.
   `LocalSobolev.weak` uses real smooth compact tests in the given open
   set. `derivative_unique` proves agreement a.e. and `derivative_zero`
   keeps the original representative. `weak_iff_coordinates` and
   `localSobolev_iff_coordinates` allow reconstruction from any finite
   orthonormal basis. `ordered` is a Hilbert sum indexed by all strings
   in `Fin a → Fin 3`. Theorems `ordered_weak`, `ordered_zero` and
   `ordered_norm_sq` include repeated directions and the empty string.
3. `JetIndex s` contains each multi-index of degree at most $s$ once.
   `unweightedNorm` and `weightedNorm` take values in extended nonnegative
   reals. The equalities `unweightedSq_eq_integral` and
   `normSq_eq_integral` identify the squared norms with the given integrals.
   `normSq_coordinates` and `unweightedSq_coordinates` identify them with
   the sum over orthonormal coordinates. `norm_order_zero`,
   `norm_order_one` and `norm_order_two` prove the three displayed
   specializations on any open domain.
4. `MemNearInfinity` quantifies over both radii and a smooth cutoff, then
   tests the zero extension. `MemNearInfinity.congr` shows independence
   of values outside the exterior and on null sets.
5. The same definitions apply to the whole space with `Ω = ⊤`.
   `memL2Weight_iff` identifies order zero with a single weighted L²
   condition. `support` is relative essential support using
   `Sobolev.essSupport`. Both membership and size respect restricted
   a.e. equality.

## Measure and calculus inputs

* B1 uses the [affine dilation](../Curvature/Measure/Dilation.lean)
  with zero translation. `dilation_borel`, `dilation_completed`,
  `lintegral_dilate` and `integral_dilate` and their completed versions
  retain the image of the integration set and the factor $t^{-3}$.
* B2 uses `conjugate_holder`, `finite_holder`, `norm_convergence_in_measure`,
  `subsequence_ae`, both sum bounds and the
  [Bochner background](../Curvature/Parabolic/Background/Bochner.lean)
  for `lp_complete` and `dominated_convergence`.
* B6 uses `bilinear_chain`, `smooth_add`, `smooth_mul`,
  `smooth_inverse_power`, `integral_derivative`, `interval_parts` and
  `interval_integrable_deriv`. The general chain and composition rules
  are in [Calculus](../Curvature/Parabolic/Background/Calculus.lean).
* B7 uses `compact_image`, `compact_balls`, `continuous_uniform`,
  `uniform_limit`, `compact_subsequence`, `compact_closure`,
  `positive_open`, `finite_compact` and `euclidean_volume_haar`,
  along with finite-dimensional properness in the calculus background.
* B10 uses `borel_representative` for the completion of restricted
  volume. `size_completion`, `weighted_representative` and
  `test_completion` transfer sizes, membership and test integrals.
  B11 uses `l2_norm` and `l2_sum_bound`.

## Hilbert realization

`Hs 𝕜 E Ω s δ` is the subspace `graph 𝕜 E Ω s δ` of the finite
`PiLp 2` sum of L² classes. Each `weakTest` is a continuous linear map
using the inverse weight on the test and on its differentiated version.
`graph_closed` and `mem_graph_iff` identify the intersection of kernels.
`Hs.repr` recovers the function from the zero entry.
`Hs.mem`, `MemWeighted.repr_toHs`, `MemWeighted.toHs_eq_iff` and
`Hs.toHs_repr` prove both directions of the identification.
`Hs.norm_eq` and `MemWeighted.norm_toHs` give the isometry.

`finite_dimensional_hilbert` uses the real restriction of scalars for the
tests. `pairing_integral` uses the original scalar field with the linear
argument first. The instances in `array_hilbert` and `real_hilbert`
include a zero-dimensional target. For every $U$ with compact closure
inside $Ω$, `Hs.localPartial` is a continuous linear restriction into
L² on $U$. Its representative is identified by `Hs.localPartial_ae`.
`complete_and_local_limit` assembles completeness and convergence.
No lower bound on the measure of $U$ or $Ω$ is required.

## Application to ball extension

[Comparison](../Curvature/Extension/Ball/Comparison.lean) supplies the
two coordinate estimates for [Theorem 24.7](../../Blueprint/part05.tex#L5777-L5850)
in `Curvature.Extension.Ball`. `coordinate_le_iteratedFDeriv` uses unit
coordinate vectors. `iteratedFDeriv_le_coordinate` bounds the operator
norm by $3^m$ times the square root of the multi-index square sum. The
constant is independent of the target dimension.

## Exterior equations and coordinate changes

[The ordered norm](../Curvature/Weighted/EllipticNorms.lean) counts
mixed partials with their multiplicities. [The Euclidean inverse](../Curvature/Weighted/Euclidean.lean)
is a single real linear isomorphism on equivalence classes. Its
ordered estimates give the constants √3 and 7. Use the representative
identities when passing to [weak geometric operators](../Curvature/Weighted/GeometricOps.lean).

[The anchored correction](../Curvature/Weighted/Anchored.lean) solves
for gradients in the multi-index norm. With the divergence index fixed,
the three differentiated indices give three distinct multi-indices
of order two. This yields the sharper operator bound 7√3 while keeping
the numerical majorant 18. [Local regularity](../Curvature/Weighted/Anchored/Regularity.lean)
uses the local Hessian estimate on the differentiated flux. After
recovering a smooth curl-free representative, take its potential
with value zero at the origin.

[ExteriorChart](../Curvature/Harmonic/Exterior/Basic.lean) records a
coordinate diffeomorphism onto the full exterior and both the
harmonic and ellipticity conditions. The
[order theorem](../Curvature/Harmonic/Exterior/Orders.lean) uses the
midpoint of the two radii to measure the weighted input. At orders
zero and one the numerical factor is √2. At order q at least two,
the extra assumption is finiteness of the single intrinsic size at
q−1. [The radius](../Curvature/Harmonic/Exterior/Orders/Uniform.lean)
is chosen before this size is supplied to the bound.
[Scalar control](../Curvature/Harmonic/Exterior/Induction.lean) on
the exterior is joined to [classical arrays on the annulus](../Curvature/Harmonic/Exterior/Annulus.lean)
without changing the original coordinate map.

[The pointwise change of tensor components](../Curvature/Weighted/TensorChange/Image.lean)
uses the Frobenius norm of the Jacobian of the displacement. Its two
derivative arrays give the second and third derivatives in Lemma 133.2.
[The weighted transfer](../Curvature/Weighted/TensorTransfer.lean)
uses the pullback identities to prove smoothness of both image fields
and carries the two different weights to the image. The quadratic
bounds on the resulting metric are 8/25 and 8/3.

## Cutting off an exterior metric

[The exterior estimate](../Curvature/Weighted/ExteriorCutoff/Estimate.lean)
uses a sum of L² sizes of the ordered arrays. Its
[comparison with the multi-index norm](../Curvature/Weighted/ExteriorCutoff/Size.lean)
applies on the specified exterior. The product vanishes on the closed
inner ball together with both derivatives. This permits measuring the
input on the exterior of the moving radius. The
[tail limit](../Curvature/Weighted/SmallFill/Tail.lean) does not assume
that the original input has a global Sobolev extension.

For [the small fill](../Curvature/Weighted/SmallFill/Fill.lean) use
the compact symmetric ball of radius 1/4 about the identity for the
[density estimates](../Curvature/Harmonic/Finish/Coefficient/Chain.lean).
The [quadratic gradient term](../Curvature/Weighted/SmallFill/Quadratic.lean)
pairs a weighted L⁶ norm with an unweighted L³ norm. The chosen integer
radius works simultaneously for the metric, positivity and density.
For [the separate sixth-power estimate](../Curvature/Weighted/ExteriorCutoff/Six.lean)
the inner radius may be arbitrarily small. A cutoff with an open
plateau allows extension by zero before applying the weighted
whole-space inequality.

## The full end and harmonic data

[The pointwise estimate](../Curvature/Weighted/ExteriorMetric/Pointwise.lean)
dilates a unit ball whose closure stays in the original end. Its numerical
constant is independent of the inner radius and the target array.
[Compact cores](../Curvature/Green/EndCores.lean) need an upper comparison
on the entire exterior. The lower comparison can start farther out.

[The harmonic change of coordinates](../Curvature/Harmonic/Exterior/Coordinates.lean)
uses the same fill radius L for all columns and the new exterior of
radius 3L. The correction has derivative at most 1/4 in Frobenius norm.
The filled equation is available pointwise in divergence and Christoffel
form and almost everywhere for the weak operator. Restricting the
global inverse gives the new chart. [The integer-order statement](../Curvature/Harmonic/Exterior/Data.lean)
keeps this chart fixed as the order and outer radius vary. At order q
at least two it uses only the finiteness of the initial size of order q−1.

## One atlas for the scalar inverse

[CoreAtlas](../Curvature/Weighted/Elliptic/Basic.lean) contains the charts,
the partition, the weight and the end radii. Its parameters are fixed
before a metric is supplied. `AtlasData hg` adds comparison on the full
charts and weighted decay. Core and end labels form a disjoint sum, so
counting both kinds of pieces never identifies labels by their indices.
[The partition Hilbert space](../Curvature/Weighted/Elliptic/Hilbert.lean)
is a closed subspace of a finite Hilbert sum. Its norm uses the Fourier
integer norm on cores and the multi-index weighted norm on the ends.
The measurable reading of a field and the assembly of its pieces agree
almost everywhere for every allowed metric. [Uniform comparison](../Curvature/Weighted/Elliptic/Source/Uniform.lean)
gives constants with the atlas and numerical comparison parameter as
arguments, including arbitrary covariant and contravariant slot counts.

The [common test constant](../Curvature/Weighted/Elliptic/Completion/Uniform.lean)
can be chosen by selecting any admissible metric once on a nonempty
class. The empty class uses one. Disjointifying the cover keeps the
exact powers of the comparison factor. The scalar L⁶ power is 1/4 and
the dual L² power is 5/4. [Energy realization](../Curvature/Weighted/Elliptic/Completion/Realization.lean)
uses smooth compact approximants of each partition piece. For a core
one cuts off around the compact support. On an end one cuts off the
compact complement of the chart inside the complement of the support,
then subtracts the cutoff from one. The derivative of either multiplier
is compactly supported. The pulled back tests converge in L⁶ and are
Cauchy in energy. Weak uniqueness identifies the differential after
summing. [Hardy](../Curvature/Weighted/Elliptic/Hardy.lean) uses Fatou on
a subsequence of the common approximants and applies to any test
Sobolev constant, including the atlas-wide choice.

The [weak operator](../Curvature/Weighted/Elliptic/Operator.lean) is a
representative defined on a countable chart cover. The second derivative
of a transition cancels in the covariant Hessian and taking a trace
in the transported basis gives agreement almost everywhere.
[The energy form](../Curvature/Weighted/Elliptic/Solution/Form.lean)
has coercivity constant one. The map into the dual, the integral weak
equation and all three absolute integrability conditions refer to the
same scalar representatives. [The test transfer](../Curvature/Weighted/Elliptic/Critical/Weak.lean)
works in both directions. The chart-to-manifold direction uses a finite
sum of partition tests followed by density.

For [the central inverse](../Curvature/Weighted/Elliptic/Critical.lean),
take a common radius R with 7 times the exterior error at most 1/2.
Keep the recovery constant on the [specified compact buffers](../Curvature/Weighted/Elliptic/Critical/Compact/Recovery.lean)
as a separate argument. The estimate first absorbs the finite truncated
norm, then passes to the limit over balls by monotone convergence of
the three ordered square integrals. The real inverse estimate uses the
weighted L² norm of the source. [UniformCentral](../Curvature/Weighted/Elliptic/UniformCentral.lean)
chooses the radius and recovery constant before the metric, second form,
potential and right-hand side. [The lapse](../Curvature/Weighted/Elliptic/Lapse.lean)
uses the two inverses at the given potential and at zero together with
a common radius.

For [conjugation](../Curvature/Weighted/Elliptic/Conjugation.lean) let
λ = log w. Multiplication by cos λ and sin λ has zero growth in each
partition norm. Applying the scalar Laplacian to these two products
and using the circle identity isolates both corrections. The
zero-potential forward bound therefore controls both correction norms.
[Fourth-power recovery](../Curvature/Weighted/Elliptic/GraphRecovery.lean)
freezes the principal coefficient near each support. Integrating over
every centre of the cutoffs turns the two multiplicities into the
volumes of balls of radii r and 2r. The global Hessian norm may still
be infinite when applying Tonelli. The factor 8 between the volumes
is independent of the radius. The resulting graph bounds accept
common upper caps on both metric derivatives and the potential.

[The shifted inverse](../Curvature/Graph/Shifted.lean) uses one
positive shift for every member of the auxiliary Jacobi family.
The central inverse and the two correction norms have separate
uniform bounds. [The perturbation](../Curvature/Graph/Shifted/Hilbert/Perturbation.lean)
is strictly below one half. Conjugate using the two weight
isomorphisms before lifting the equivalence to the mixed graph
norms. [The margin argument](../Curvature/Graph/Shifted/Margin.lean)
uses the two inclusions on the same representatives. Injectivity
identifies the preimages and full support of metric volume identifies
the continuous lapse everywhere. [Label estimates](../Curvature/Graph/Labels.lean)
hold on the working sets and their enlargements. The transfer uses
any fixed ordering and is independent of it on compatible inputs.
