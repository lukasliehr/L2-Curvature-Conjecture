# Geometry and the two boundary caps

## Checked results

Each file below is a module under `Curvature.Geometry`. Declarations live in
`Curvature` and its indicated subnamespaces. The table distinguishes a complete lemma from
the part of a larger argument proved in the file.

| Module | Blueprint | Checked scope |
|---|---|---|
| [LocalInverse](../Curvature/Geometry/LocalInverse.lean) | [10.5, `st:xb-010:smooth-local-inverse`](../../Blueprint/part02.tex#L7035-L7084) | `smoothLocalInverse` gives one open partial homeomorphism with a smooth inverse on its entire target. The injective, linear equivalence and determinant variants cover the finite-dimensional criteria, including dimension zero. |
| [CapJets](../Curvature/Geometry/CapJets.lean) | [`st:xb-001:smooth-local-composition`](../../Blueprint/part01.tex#L279-L319), [`st:fm029-2:half-space` (1)](../../Blueprint/part05.tex#L8609-L8657) | `smoothLocalComposition` composes subtype extensions. `ambientJet_eq`, `halfSpaceJets_eqOn` and `closedSlabJets_eqOn` prove ordinary jet uniqueness, with unrestricted ambient inputs at both caps. `singleton_jet_nonunique` verifies the obstruction to using singleton values alone. |
| [Covariant](../Curvature/Geometry/Covariant.lean) | [`st:geometry:tensor-derivative`](../../Blueprint/part02.tex#L8014-L8051), `sc:geometry:covariant-tensor` | `slotAction_apply` and `covDeriv_apply` prove the input-slot formula for all covariant ranks. `covJet_succ` prepends one direction. `contDiffOn_covJet` and `covJet_eqOn` give smoothness and extension independence for a smooth field and smooth connection coefficients in a chart. |
| [Christoffel](../Curvature/Geometry/Christoffel.lean) | [`sc:geometry:levi-civita`](../../Blueprint/part02.tex#L7873-L7896), `sc:geometry:christoffel` | `IsMetricOn.smooth_inverse` and `smooth_christoffel` give smoothness in an open chart. `christoffel_lower`, `christoffel_symm`, `compatible`, and `christoffel_unique` prove the formula, symmetry, compatibility and uniqueness of the coefficients. `IsMetricOn.covJet_eqOn` uses each metric extension's own connection. |
| [Curvature](../Curvature/Geometry/Curvature.lean) | [`st:geometry:curvature-def`](../../Blueprint/part02.tex#L8160), [`sc:geometry:curvature-components`](../../Blueprint/part02.tex#L8212-L8222), [`st:zp-s208:cap-jets`](../../Blueprint/part20.tex#L4923) | `curvatureOp_apply` and `curvature_apply` implement the chart formula with the manuscript's slot order. `IsMetricOn.smooth_curvatureJet` and `IsMetricOn.curvatureJet_eqOn` prove smoothness and extension independence at every order, including the original face. |
| [ChartChange](../Curvature/Geometry/ChartChange.lean) | [`sc:geometry:connection-transition`](../../Blueprint/part02.tex#L7893), [`st:fm203-1:isometry`](../../Blueprint/part19.tex#L7957-L8051) | `MetricPullbackOn.invertible` and `christoffel_map` prove invertibility of the differential and the inhomogeneous connection rule under a smooth equal-dimensional pullback on the allowed side. |
| [TensorTransport](../Curvature/Geometry/TensorTransport.lean) | [`st:geometry:tensor-derivative`](../../Blueprint/part02.tex#L8014-L8051), [`st:zp-s208:cap-jets`](../../Blueprint/part20.tex#L4923) | `MetricPullbackOn.covJet_map` transports all covariant derivatives of a covariant tensor through every slot. |
| [CurvatureTransport](../Curvature/Geometry/CurvatureTransport.lean) | [`st:fm203-1:isometry`](../../Blueprint/part19.tex#L7957-L8051) | `MetricPullbackOn.curvatureOp_map`, `curvature_map` and `curvatureJet_map` give the curvature identities in open representatives, including a face mapped into the target interior. |
| [VectorFields](../Curvature/Geometry/VectorFields.lean) | [`st:geometry:connection-def`](../../Blueprint/part02.tex#L7850), [`st:geometry:curvature-tensor`](../../Blueprint/part02.tex#L8212) | The chart vector derivative satisfies the connection laws, torsion and metric identities. `MetricPullbackOn.vectorDeriv_map` gives the transition rule. `curvatureOp_eq_commutator` identifies the component formula with the commutator using mathlib's bracket. |
| [Observer](../Curvature/Geometry/Observer.lean) | [`st:fm010-1:observer-frame`](../../Blueprint/part02.tex#L7688-L7710), [`st:geometry:observer-def` (1)](../../Blueprint/part02.tex#L7712) | `LorentzFrame.adapt` gives a frame with the prescribed timelike unit vector. `spatial_span`, `ortho` and `observer_pos` identify the orthogonal complement and prove positivity. |
| [Contraction](../Curvature/Geometry/Contraction.lean) | [`st:geometry:observer-def` (2)](../../Blueprint/part02.tex#L7712), [`st:zp-s208:observer-norms`](../../Blueprint/part20.tex#L7751) | `OrthoFrame.contract_eq_sum`, `contract_nonneg` and `contract_eq` give the inverse-matrix contraction, positivity and basis independence for every covariant rank. `LorentzFrame.observer_contract_map` transports squared lengths with the observer. |
| [MetricExtension](../Curvature/Geometry/MetricExtension.lean), [ComponentExtension](../Curvature/Geometry/ComponentExtension.lean) | [`st:zp-s208:cap-jets`](../../Blueprint/part20.tex#L4923-L4996) | `exists_metric_extension_of_entries` gives an open smooth metric extension of the same signature from individual component extensions. `Form.eventually_congruent` proves local constancy of signature directly. |
| [ManifoldMetric](../Curvature/Geometry/ManifoldMetric.lean) | [`st:coarea:conventions` (C1)](../../Blueprint/part06.tex#L5100), [`st:zp-s208:cap-jets`](../../Blueprint/part20.tex#L4923) | `chartD`, `chartMetric` and `chartMetric_map` connect a bilinear field on mathlib tangent spaces to the chart model. `exists_metricRepresentative` supplies the metric extension from the coordinate hypotheses. |
| [ManifoldJets](../Curvature/Geometry/ManifoldJets.lean), [Ambient](../Curvature/Geometry/Ambient.lean) | [`st:zp-s208:cap-jets`](../../Blueprint/part20.tex#L4923), [`st:fm203-1:isometry`](../../Blueprint/part19.tex#L7957-L8051), [`st:ff001-1:observer`](../../Blueprint/part01.tex#L1335) | `SmoothMetric.jet` computes a tensor on the full manifold tangent space. `jet_eq`, `jet_on`, `jet_map` and `differential_invertible` give the compatible chart formulas and isometry identities. `observerSq_nonneg` and `observerSq_map` give positivity and transport with the observer. |
| [HalfSpaceInverse](../Curvature/Geometry/HalfSpaceInverse.lean) | [`st:fm029-2:half-space` (2)](../../Blueprint/part05.tex#L8609-L8657) | `halfSpace_sign`, `halfSpaceInverse` and `euclideanHalfSpaceInverse` prove the inverse preserves the face and the allowed side, using strict monotonicity on transverse lines. |
| [Ricci](../Curvature/Geometry/Ricci.lean), [Intrinsic](../Curvature/Geometry/Intrinsic.lean) | [`st:geometry:ricci-def`](../../Blueprint/part02.tex#L8293), [`st:fm203-1:isometry`](../../Blueprint/part19.tex#L7957-L8051) | `ricci` traces the endomorphism $u \mapsto R(u,v)w$. `scalarCurvature` traces the raised-index operator. `SmoothMetric.ricciJet`, `scalar`, `VacuumOn` and `Vacuum` give the geometric definitions, with chart and transport formulas. |
| [Bianchi](../Curvature/Geometry/Bianchi.lean) | [`sc:geometry:algebraic-bianchi`](../../Blueprint/part02.tex#L8246-L8291) | `SmoothMetric.mixed_eq` and `lower_mixed` identify the vector curvature with the lowered tensor. `four_swap_first`, `four_swap_last`, `pair_symmetry` and `first_bianchi` prove the identities on actual tangent spaces. |
| [RicciFrames](../Curvature/Geometry/RicciFrames.lean) | [`st:geometry:ricci-frames`](../../Blueprint/part02.tex#L8311-L8349) | `IsMetricOn.ricci_eq_sum`, `scalar_eq_sum` and `SmoothMetric.signed_traces` give the component and frame identities. `SmoothMetric.ricciValue_symm` and `ricciValue_on` supply symmetry and smooth chart representatives, using `IsMetricOn.smooth_ricci`. |
| [Atlas](../Curvature/Geometry/Atlas.lean), [MetricAtlas](../Curvature/Geometry/MetricAtlas.lean), [Riemannian](../Curvature/Geometry/Riemannian.lean) | [`st:xb-010:chart-differential`](../../Blueprint/part02.tex#L6756-L6916) | `Atlas.differential`, `coordinateBasis`, `coordinate_deriv` and `transition_apply` cover maximal-atlas coordinates. `smoothEntries_iff_riemannianMetric` proves equivalence to the mathlib structure, using `bounded_unit` and the preferred trivialization. |
| [Bracket](../Curvature/Geometry/Bracket.lean) | [`st:xb-010:chart-bracket`](../../Blueprint/part02.tex#L6918-L6990) | `Atlas.chart_bracket`, `chart_bracket_sum` and `bracket_action` give the coordinate difference, the sum on a finite basis and the scalar commutator on an open domain. |
| [InverseMetric](../Curvature/Geometry/InverseMetric.lean) | [`st:geometry:inverse-metric`](../../Blueprint/part02.tex#L7640-L7686) | `IsMetricOn.smooth_inverse_entry`, `inverse_deriv`, `cometric_deriv` and `inverse_entry_deriv` prove smoothness and differentiation, including the double sum. `SmoothMetric.invertible`, `inverse_map` and `inverse_entry` handle coordinate independence. |
| [Connection](../Curvature/Geometry/Connection.lean), [AtlasConnection](../Curvature/Geometry/AtlasConnection.lean) | [`sc:geometry:levi-civita`](../../Blueprint/part02.tex#L7873), [`st:fm203-1:isometry`](../../Blueprint/part19.tex#L7957-L8051) | `SmoothMetric.vectorDerivative` uses the full tangent spaces. `vectorDerivative_map` handles pullbacks and `vectorDerivative_inChart` works in every maximal-atlas chart in a boundaryless model. |
| [RegularSections](../Curvature/Geometry/RegularSections.lean) | [`st:geometry:bracket`](../../Blueprint/part02.tex#L7824) | `Atlas.regularOn_iff_coords`, `bracket_transition`, `bracket_continuous` and `bracket_smooth` prove regularity and coordinate independence on arbitrary open domains. |
| [OpenConnection](../Curvature/Geometry/OpenConnection.lean), [LeviCivita](../Curvature/Geometry/LeviCivita.lean), [ConnectionCoordinates](../Curvature/Geometry/ConnectionCoordinates.lean) | [`st:geometry:connection-def` and `sc:geometry:levi-civita`](../../Blueprint/part02.tex#L7850-L8012) | `SmoothMetric.isLeviCivitaOn`, `IsLeviCivitaOn.koszul`, `SmoothMetric.cov_unique` and `leviCivita` give existence and uniqueness on every open set. `vectorDerivative_curve` permits either endpoint on any nontrivial interval. `christoffel_components`, `christoffel_transition`, `cov_components` and `cov_constant` recover the chart identities. |
| [GeometricCurvature](../Curvature/Geometry/GeometricCurvature.lean), [CurvatureTensor](../Curvature/Geometry/CurvatureTensor.lean) | [`st:geometry:curvature-def` and `st:geometry:curvature-tensor`](../../Blueprint/part02.tex#L8160-L8244) | `SmoothMetric.mixed_eq_commutator` proves the intrinsic commutator on open sets. `curvatureTensor`, `mixedTensor`, their evaluation and component formulas and the two smoothness proofs give actual tensor-product fields. |
| [AlongMap](../Curvature/Geometry/AlongMap.lean) and [supporting modules](../Curvature/Geometry/AlongMap) | [`st:geometry:along-map`](../../Blueprint/part02.tex#L8463-L8584) | `AlongMap.along_map` proves continuity, metric compatibility, zero torsion and the curvature commutator along a C¹ map. `coords_D`, `components` and `D_pullback` give the coordinate formula and its agreement with the ambient derivative. |
| [ConnectionScaling](../Curvature/Geometry/ConnectionScaling.lean), [CurvatureScaling](../Curvature/Geometry/CurvatureScaling.lean) | [`st:fd008-1:connection`](../../Blueprint/part02.tex#L5102-L5166) | `SmoothMetric.connection_scaling` proves equality of the connections and mixed curvature and the precise factors for Ricci and lowered curvature. `jet_scale` and `ricciJet_scale` give the corresponding identities of the full ambient hierarchies. |
| [JetScaling](../Curvature/Geometry/JetScaling.lean) | [`st:fd008-1:jets`](../../Blueprint/part02.tex#L5378-L5417) | Given equal connection coefficients, `Cap.jets_smul` commutes every real multiple with all ordered derivatives of an ambient tensor field. The first lower slot is the new derivative direction. |
| [HarmonicBackground](../Curvature/Geometry/HarmonicBackground.lean) and [supporting modules](../Curvature/Geometry/HarmonicBackground) | [`st:harmonic-a:background`](../../Blueprint/part03.tex#L6201-L6422) | `glue_closed` works with maps defined on the pieces, `interval_parameter` permits infinite-dimensional parameters, `inverse_frobenius` treats the second matrix norm, and `radial_halfline` keeps infinite integral values. The module lists the imported results used for the other clauses. |
| [Laplacian](../Curvature/Harmonic/Laplacian.lean), [TensorNorm](../Curvature/Harmonic/TensorNorm.lean) | [`st:harmonic-a:conventions` (1) and (3)](../../Blueprint/part03.tex#L6572-L6673) | `divergence_gradient` gives the coordinate identity for a C² function on an open set. `IsRiemannian.tensorNorm_finite` gives finite geometric Lᵖ sizes for continuous mixed tensors on compact closures. `Harmonic.ricciSize_finite` applies this result to Ricci. |
| [Clock](../Curvature/Geometry/Clock.lean), [ClockTransport](../Curvature/Geometry/ClockTransport.lean), [Levels](../Curvature/Geometry/Levels.lean) | [`st:wave-atlas:normal-field`](../../Blueprint/part19.tex#L7824), [`st:fm203-1:isometry`](../../Blueprint/part19.tex#L7957-L8051) | `normal_unit`, `normal_future`, `SmoothMetric.smooth_normal`, `level_tangent`, `velocity_coord`, `normal_at_unit_time_row` and `secondForm_map` use the actual clock gradient and preserve the clock kernels. |
| [Current/Lengths](../Curvature/Geometry/Current/Lengths.lean), [Current/Algebra](../Curvature/Geometry/Current/Algebra.lean) | [`st:ordinary:current`](../../Blueprint/part11.tex#L1246) | `Current.divergence_identity` and `divergence_estimate` prove the ordered sums and estimates in a normal frame. |
| [EmbeddedClock](../Curvature/Geometry/EmbeddedClock.lean) | [`st:wave-atlas:normal-field`](../../Blueprint/part19.tex#L7824-L7861), [`st:fm203-1:isometry`](../../Blueprint/part19.tex#L7957-L8051) | `normal_future_oriented`, `IsLorentzian.level_normal`, `SmoothMetric.derivativeAlong_restrict`, `level_secondForm`, `normal_future_map` and `embedded_level_transport` use the shared orientation and the geometric induced tensors. |
| [ObserverTensor](../Curvature/Geometry/ObserverTensor.lean), [ObserverMeasure](../Curvature/Geometry/ObserverMeasure.lean), [ObserverSize](../Curvature/Geometry/ObserverSize.lean) | [`st:geometry:observer-def`](../../Blueprint/part02.tex#L7712-L7749) | `IsLorentzian.observerSquared_ortho`, `observerSquared_components`, `observerSquared_covariant`, `Observer.measurable_observerSquared` and `IsLorentzian.observerL2` cover mixed tensors, chart gluing, extended sizes and a.e. equality. |
| [Current](../Curvature/Geometry/Current.lean) and [its supporting modules](../Curvature/Geometry/Current) | [`st:ordinary:current`](../../Blueprint/part11.tex#L1246-L1310) | `Current.ordinary_current_any_basis` proves the estimate with constant $4m^2$ and the exact curvature identity for $Q=0$. The frame computations start with `Current.ordinary_current`, then `Current.Bound.change` removes the choice of normal frame. |

A map on an open chart domain is represented by a total function with hypotheses
restricted to the domain. The local inverse is restricted to the open set where the
differential is invertible. This restriction matters when passing from smoothness
of the inverse at one point to smoothness on a fixed open set.

For signature preservation fix the invertible symmetric form $B$ at the base
point. On all bilinear forms set $F(X)=B+X+X^t B^{-1}X/4$, in matrix notation.
Its derivative at zero is the identity. Its quadratic term is symmetric even
when $X$ is arbitrary. The local inverse therefore takes nearby symmetric forms
to symmetric $X$. For such $X$, $F(X)$ is congruent to $B$ via
$I+B^{-1}X/2$. This gives the extension directly from the inverse theorem.
It does not prove the eigenvalue perturbation bound of
[the separate spectrum lemma](../../Blueprint/part05.tex#L8657).

For [derivatives along a map](../../Blueprint/part02.tex#L8463-L8584), the hypotheses
in `AlongMap.Regular` and `AlongMap.Mixed` specify only the derivatives
of the components in the indicated parameter directions.
`regularAt_iff_components` and `mixedAt_iff_components` show that testing
each scalar coordinate suffices. The two applications of the real mean
value theorem in `MixedAt.scalar_commute` identify the four-point
difference quotient at two possibly different interior points. Continuity
of both mixed partials gives equality at the base point. The proof never
requires pure second derivatives or a twice differentiable map.

## Keep directions ambient

A covariant rank `q` field has chart representatives `E → E [×q]→L[ℝ] ℝ`.
The tensor derivative is the ordinary derivative minus the sum of the connection
actions on its inputs. To implement the sum, differentiate simultaneous substitution
of linear maps into the tensor at the identity, with the same infinitesimal map
in each position. The result is a continuous bilinear operator on an endomorphism
and a tensor. The next derivative acts on every input, including earlier
differentiation directions. The chart curvature evaluates on `(u,v,z,w)` as
`g (R(u,v)w) z`, so `curvatureJet g j` has rank `4 + j`.

For the [time charts](../../Blueprint/part20.tex#L4445-L4501) the clock is a real coordinate on
the subtype. The upper endpoint chart reverses its direction. In [the boundary
convention](../../Blueprint/part06.tex#L5100-L5138), chart components have actual smooth
extensions to ambient open neighbourhoods. The half-space has
`ModelWithCorners.uniqueDiffOn`. For product coordinates,
`(uniqueDiffOn_Icc hab).prod hΩ.uniqueDiffOn` works for `a < b` and open spatial
domain `Ω`. Either argument gives equality of the ordinary derivatives of the
extensions on the whole allowed side. Induction therefore gives the same
covariant jets. No equation off the original side enters this argument.

For a singleton cut, restrict the already computed jets of the containing
development, or supply the local extensions and their agreement data as in
[79.10](../../Blueprint/part11.tex#L9564). A singleton value cannot determine a time derivative.
Likewise, restricting a curvature jet to a leaf changes its base point to
`j_s p` and retains every slot on `TangentSpace I (j_s p)`. A pullback by
`dj_s` in the input slots would lose the normal components required by
[the prescribed estimate](../../Blueprint/part01.tex#L1890-L1932).

## Manifold integration

`SmoothMetric I g` records symmetry, injectivity of index lowering and smooth scalar
entry extensions. `SmoothMetric.jet` chooses an extension at each point.
`HasChartExtensions I I id` expresses the smooth open extension convention
on chart transitions. Under this condition `SmoothMetric.jet_on` gives one
smooth representative across all points of each chart neighbourhood, including
the face. For a map between manifolds, `HasChartExtensions I J Φ` is the same
local condition with the given map inserted. Its chart derivative acts by
`mfderiv I J Φ` on all ambient slots. The isometry proofs allow independent
source and target carrier universes.

* Use separate universe-polymorphic carriers with `ChartedSpace`, `IsManifold`,
  Hausdorffness, second countability and Borel measurable structures.
  The initial boundaryless model is `EuclideanSpace ℝ (Fin 3)`. The spacetime face
  model is `EuclideanHalfSpace 4`, with extended charts in
  `EuclideanSpace ℝ (Fin 4)`. Keep the open-extension condition on transitions
  and components explicit. In mathlib's pinned
  [chart API](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean#L481)
  the extended chart target already has unique differentiability.
* The smooth metric condition `IsMetricOn` uses an invertible continuous map to the
  dual. This treats either signature. Mathlib's
  [metric compatibility predicate](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Metric.lean#L155)
  starts with fibre inner products. It cannot itself impose the Lorentzian
  Levi-Civita condition. Use the Lorentzian form for the connection and the
  positive observer form of [Part 20](../../Blueprint/part20.tex#L7751-L7809) for the size.
  Spatial sizes instead use the induced positive metric.
* The mixed algebra lives in [Tensor](../Curvature/Tensor). The ambient curvature
  hierarchy above covers fully covariant slots.
* The geometric constructions used in the theorem statements must come from the
  data and the actual metric. The [construction](../../Blueprint/part01.tex#L1586-L1625)
  assumes finiteness at every initial order. The [given-development estimate](../../Blueprint/part01.tex#L1890-L1932)
  starts from a prescribed admissible development and uses order-specific
  finiteness. Neither theorem follows from the chart lemmas alone.

## Scope of the geometric interfaces

* **`st:geometry:observer-def`.** The input is a unit timelike observer
  and a tensor with arbitrary upper and lower ranks. The metric equivalence is
  constructed from the positive observer form. In a Lorentz frame adapted to the
  observer, `Tensor.metricPair_ortho` gives the sum of squares. In arbitrary
  coordinates a metric matrix appears in each vector slot and its inverse in each
  covector slot. The measurable field theorem applies over a continuous
  parametrization from a second-countable space whose opens are measurable.
  This includes any subset of the manifold with its relative topology. It assumes
  measurable components in every chart patch and proves measurability after
  contraction. The extended size agrees with the scalar length's `eLpNorm`,
  respects a.e. equality and scalar multiplication, has the triangle inequality,
  and vanishes exactly for a.e. zero sections. `Observer.zeroExtend_conull`
  treats data given only on a measurable conull subset.
* **`st:wave-atlas:normal-field`.** With a timelike clock gradient the
  chosen lapse is positive and the velocity has clock differential one. The
  orientation hypothesis says that the negative gradient is future in
  `DivCurl.TimeOrientation`. It implies the normalized field is future.
  `IsLorentzian.level_normal` proves smoothness, unit length, orthogonality and
  positivity for restrictions to immersed clock levels. The component formula
  uses the actual inverse metric, with the time index supplied explicitly.
* **`st:fm203-1:isometry`.** A smooth equal-dimensional pullback
  transports all ambient curvature slots. Equality of clock differentials then
  transports the gradients, lapse, oriented normals and clock kernels.
  `SmoothMetric.embedded_level_transport` assumes the level maps commute with the
  given ambient map and gives the pullback identities for `inducedField` and
  `Hypersurface.secondForm`. The proof works with boundary models on either side.
  It requires neither an ambient field equation nor equality of clock values.
* **`st:zp-s208:observer-norms`.** [The full-leaf norms](../Curvature/Introduction/Development/Observer.lean)
  use the Borel measure of the induced leaf metric. Every derivative
  slot of the ambient jet stays ambient. The squared length is smooth
  on the leaf, including at an attained face. The [isometry result](../Curvature/Introduction/Development/ObserverTransfer.lean)
  identifies the actual full leaves on the two capped developments
  and preserves both forms, all volume radii and all observer sums.
* **`st:ordinary:current`.** `Current.SmoothConnection` requires
  `ContMDiffCovariantDerivativeOn` on every open set. The estimate uses the
  metric compatibility of the target connection. The source needs no additional
  metricity hypothesis. The normal-frame proof keeps all boundary directions
  through derivatives within the extended chart target, and
  `Current.curvatureMap_eq` identifies the commutator with the curvature of
  the given connection.

## Spatial jets and positive normalization

The [finite jet](../Curvature/Optical/JetProducts.lean) is the
maximum of the operator norms through the specified order. At zero
it uses the norm of the value. The composition bound takes the
maximum of the partition counts and one. For a bilinear map the local
binomial expansion gives the exact factor 2^m. Both estimates hold at
a point of an open domain.

The [normalization map](../Curvature/Optical/PositiveMaps.lean) uses
the Frobenius norm on symmetric matrices and square sums on products.
The lower bound on the quadratic form places the compact comparison
set inside the positive domain. Its two momenta can be antipodal, so
the segment between them can leave the domain. The [difference estimate](../Curvature/Optical/JetDifference.lean)
uses local Lipschitz bounds on this compact set at order zero. At each
higher order it differentiates the two compositions separately and
splits the difference into two products, each containing one difference
factor. The bounds on the fixed smooth map are chosen before the source
space. Only the prescribed jet order is needed on the two input maps.

## Normal waves and optical screens

For a scalar on any open subset of the foliation,
[the wave formula](../Curvature/Geometry/NormalWave.lean)
uses the same product chart in the divergence and Hessian calculations.
The model carries the product norm, so [the density argument](../Curvature/Geometry/NormalWave/Weight.lean)
uses the Gram determinant in an arbitrary basis. The time coefficient
is negative. Projecting the spatial Hessian contributes the mean curvature
times the normal derivative, with a positive sign.

[The optical identities](../Curvature/Geometry/OpticalBasic.lean)
use the positive time derivative to orient both null directions. The
[sections](../Curvature/Geometry/OpticalBasic/Section.lean) are the
joint levels of time and phase. Their tangent spaces are the common
kernels of the two covectors. The [local frame](../Curvature/Geometry/OpticalBasic/Frame.lean)
extends an orthonormal basis at one point and shrinks the neighbourhood
at each normalization. The [tensor product rule](../Curvature/Geometry/OpticalBasic/Tensor.lean)
uses self-adjointness of the screen projection in every covariant slot.
This leaves the derivative direction unprojected and includes scalar
fields. Reversing the spatial normal negates the spatial second form.

[Generator normalization](../Curvature/Geometry/OpticalNormalization.lean)
starts with the geodesic null gradient and determines the scale from
its time pairing. The projection of a vector orthogonal to the generator
changes it by a multiple of that generator. In the [evolution proof](../Curvature/Geometry/OpticalEvolution.lean)
this removes the complementary components of the two test derivatives.
Interchanging the last curvature slots gives the negative tidal term.
The signed trace uses a decomposition into rank-one maps and applies
also to the nonsymmetric derivative in the [divergence formula](../Curvature/Geometry/OpticalWave.lean).

The [null Riccati identities](../Curvature/Geometry/NullRiccati.lean)
include the full Ricci contribution in general dimension. The two
Raychaudhuri identities in dimension four use only the vanishing
of the Ricci contraction in the generator direction, a consequence
of the stated vacuum hypothesis. The [two-dimensional calculation](../Curvature/Geometry/TwoScreen.lean)
holds for any bilinear form. Symmetry is used separately when
identifying the trace of the square with the squared norm.

## Negative phases and the two time boundaries

The [negative phase](../Curvature/Optical/Negative/Phase.lean) uses
the existing optical phase with argument −U. This identifies the
normal V, the incoming ray B and the generator L pointwise, including
the scale b. The [screen forms](../Curvature/Optical/Negative.lean)
use projected tensor extensions. In the [frame identities](../Curvature/Optical/Negative/Frame.lean)
the screen vector can be any smooth field on a smaller open set.
The [normal derivative](../Curvature/Optical/Negative/Evolution/Curvature.lean)
is computed by differentiating δ = −g(DᵥT,V) and commuting the two
derivatives of T. This is the (V,V) component of the evolution of k.
The [second derivative of the lapse](../Curvature/Optical/Negative/Evolution/Hessian.lean)
uses the Levi-Civita connection on the slice.

The [curvature table](../Curvature/Optical/ScreenAlgebra/Table.lean)
uses the observer order T, e₁, e₂, V. Moving V to the second slot
preserves the orientation. The [fibre proof](../Curvature/Optical/ScreenAlgebra/Fibre.lean)
evaluates the left dual with both volume indices raised. Exchanging
pairs and reversing the screen indices in the mixed term gives
−ργ − σε in the [contraction](../Curvature/Optical/Contraction/Fibre.lean).
Both signs use the convention g(R(X,Y)W,Z) on X,Y,Z,W.

On the [closed slab](../Curvature/Optical/ClosedData/Basic.lean)
the phase domain is relatively open. Derivatives in the
[Christoffel symbols](../Curvature/Optical/ClosedData/Metric.lean)
and [curvature](../Curvature/Optical/ClosedData/Curvature/Value.lean)
are taken within the entire cylinder. Positive time width ensures
uniqueness in all ambient directions even at the caps.
[Local metric representatives](../Curvature/Optical/ClosedData/Curvature.lean)
are obtained by symmetrizing and shrinking a smooth extension.
[Vacuum in the chart](../Curvature/Optical/CutAmbient/Vacuum.lean)
follows on the closed side by continuity from the open normal product.
The extension may violate the field equations beyond the cap.

## Transport, curvature and mixed acceleration on the face

The [transported chart](../Curvature/Optical/Transported.lean)
has time velocity nL. The open case uses the connection along
the map. In the closed case the [projected derivative](../Curvature/Optical/Transported/Projection.lean)
in a local product chart has the same coordinate formula with
derivatives within the cylinder. The [parallel frame](../Curvature/Optical/ParallelFrame.lean)
therefore solves a linear system with the raised K acting on
the columns. Its metric Gram matrix stays fixed. The sign of
the [volume](../Curvature/Optical/ClosedData/Volume.lean) is
continuous locally in positive product charts and takes values
in {−1,1}. This fixes the orientation at every point of each ray.

The [mixed derivative calculation](../Curvature/Optical/Acceleration/Connection.lean)
uses arbitrary local screen test fields. Both the iterated time
derivative and the bracket contain the same k term applied to the
projected time derivative of the first test field. Subtraction
removes this term. The [ambient chart formulas](../Curvature/Optical/Acceleration/Chart.lean)
differentiate the full projected extensions in each slot. Apply
the [identity on the open phase](../Curvature/Optical/Acceleration/Interior.lean)
to projections of constant coordinate vectors. The
[error before curvature decomposition](../Curvature/Optical/Acceleration/Continuity.lean)
is continuous through both caps, even without choosing a continuous
family of frame vectors. After passing to the limit one can
[split the curvature into the two null contractions](../Curvature/Optical/Acceleration/Decomposition.lean).

To evaluate the [outgoing Bianchi equation](../Curvature/Optical/Negative/Bianchi.lean),
choose a positive [normal frame](../Curvature/Optical/Negative/ScreenFrame.lean)
at the point. The spatial and spacetime directions both enter
the normal frame condition. The [error estimate](../Curvature/Optical/Negative/Bianchi/Bounds.lean)
uses the two mixed entries of k and the oriented screen star,
with a common coefficient 4.

## The curvature potential in a parallel pair

[The component calculation](../Curvature/Optical/Potential/Pointwise.lean)
uses a positive product chart at the given point. The two columns of
the transported frame retain their spacetime orientation even if the
transported coordinates have the opposite sign. Thus the matrix of
the oriented area form is fixed. The weak derivative acts on
[constant real linear maps](../Curvature/Optical/Potential/Distribution.lean)
of the potential and of its error.

[Parallelism in coordinates](../Curvature/Optical/Potential/Geometry/Parallel.lean)
identifies the time derivatives of both tensor lists. The square of χ
and its product with the restricted second form use ordered sums on
the actual orthonormal basis. The derivative of the lapse factor
appears in the [spatial product rule](../Curvature/Optical/Potential/Entries.lean).
The [distributional equality](../Curvature/Optical/Potential.lean)
uses compact tests in the open slab. A potential specified only up to
a product null set needs no values on either cap.

## Rays and sections at the time caps

For [the signed Hamilton equations](../../Blueprint/part06.tex#L4202-L4280),
[Growth](../Curvature/Optical/NormalRays/Growth.lean) estimates the
squared momentum times each of two exponential weights. This avoids
division by the momentum. [Existence](../Curvature/Optical/NormalRays/Existence.lean)
uses a compact cutoff away from zero and a bounded flow. The resulting
trajectory stays in the annulus on which the cutoff is one. In the
[phase comparison](../Curvature/Optical/NormalRays.lean), local uniqueness
applies near a coincidence because the ray momentum is nonzero there.
This argument works on a half-open interval without a uniform positive
lower bound on the phase gradient.

For [the initial optical identities](../../Blueprint/part10.tex#L7659-L7737),
[Contractions](../Curvature/Optical/BoundaryOptics/Contractions.lean)
raises one index of the spatial extension of the projected second form.
The trace of that endomorphism gives the screen trace. The trace of its
adjoint composed with itself gives the squared norm. A resolution of the
projection by an orthonormal basis proves both identities pointwise.
Only the metric inverse and the projected form need smooth extensions.
[Mass](../Curvature/Optical/BoundaryOptics/Mass.lean) takes the interior
vacuum equation to the cap, where the normal spatial derivative is
computed from the slice restriction. This proof uses neither maximality
nor vacuum outside the time slab.

The [cylinder frame](../Curvature/Optical/Cylinder/Frame.lean) and
[transported plane](../Curvature/Optical/PlaneEnergy.lean) have different
hypotheses. The first uses the inverse of the null parametrization and
the spacetime metric to establish positivity and the screen isomorphism
on the entire closed slab. Its spatial frame has three vectors. The
second uses two section coordinates, comparable metrics and a time
connection. [The slot formula](../Curvature/Optical/PlaneEnergy/Slots.lean)
differentiates moving vectors in the multilinear operator norm.
In a transported optical chart, projecting the ambient derivative of
each moving vector gives exactly the time connection in coordinates.
The [face norms](../Curvature/Optical/PlaneEnergy/Face.lean) use the
literal supremum on each ray, and the lapse weight applies only to
the bulk.

## The cap gradient graph

For [Definition 75.19](../../Blueprint/part11.tex#L997-L1077), the cylinder has
the positive metric $h=n^2dt^2+\gamma_t$. The
[isometry](../Curvature/Optical/Cylinder/Isometry.lean) carries its time
unit vector to $N$. The [metricity proof](../Curvature/Optical/Cylinder/Metric.lean)
uses the local metric representative on an open set. All derivatives of
the parametrization are taken within the closed time slab.
[Section](../Curvature/Optical/Cylinder/Section.lean) identifies orthogonal
projection of the ambient derivative with the intrinsic Levi-Civita
derivative on each section. [Extension](../Curvature/Optical/Cylinder/Extension.lean)
computes the correction from changing the extension of a screen tensor
at every rank. Its slot induction uses the ambient cap derivative.

The [graph](../Curvature/Optical/Cylinder/Graph.lean) is the closure in
the sum of two real L² norms for area measure. A compact scalar test
times any constant list of derivative components separates limits.
The closed pairing argument reduces injectivity to an integration by
parts identity on compact smooth arrays. [Parts](../Curvature/Optical/Cylinder/Parts.lean)
proves that identity for a single principal derivative. Write $a$ for a
section direction and $i,j$ for spatial indices. For a test $\phi v$
put $W_{aij}=\phi v_{aij}$ and $\omega_{ai\ell}=g(\nabla^E_{e_a}e_i,e_\ell)$.
The candidate adjoint in the two spatial slots is
\[
 U_{ij}=\sum_a\left(
 v_{aij}\,\mathrm{adjointTest}(\phi,a)
 -\sum_\ell \omega_{a\ell i} W_{a\ell j}
 -\sum_\ell \omega_{a\ell j} W_{ai\ell}\right).
\]
Both connection matrices here are transposed. The density, the frame
and the [normal derivative](../Curvature/Optical/Cylinder/Normal.lean)
are smooth on the cap, so the connection coefficients are smooth and
$U$ is a compact smooth array. [The adjoint](../Curvature/Optical/Cylinder/Injective.lean)
therefore lies in L² and the first projection of the closed graph is
injective. No comparison with the Euclidean metric is used.

## Comparing the two connections on the cylinder

[Lemma 75.20](../../Blueprint/part11.tex#L1079-L1175) is proved with total
derivatives within the closed slab. The [full derivative](../Curvature/Optical/Cylinder/Full.lean)
keeps the ambient covariant derivative before projecting it to the
slice. The [Koszul rows](../Curvature/Optical/Cylinder/Koszul.lean) only
involve the section block of the null metric. [Acceleration](../Curvature/Optical/Cylinder/Acceleration.lean)
uses the symmetric Hessian of the clock, so no normal flow is needed
at a cap. The [comparison](../Curvature/Optical/Cylinder/Comparison.lean)
has one theorem for each displayed identity. [The twisted curl](../Curvature/Optical/Cylinder/Twisted.lean)
and [the transfer of a slice form](../Curvature/Optical/Cylinder/Transfer.lean)
state their square sums in the orthonormal cylinder frame.

The Hodge estimate on a transported plane separates four steps. The
[identity on one section](../Curvature/Optical/PlaneEnergy/Hodge/Identity.lean)
holds for smooth compact tensors of any rank. The curvature term uses
the exponents 2, 4 and 4. A cutoff in the plane then removes the
compact support for a [single section](../Curvature/Optical/PlaneEnergy/Hodge/Leaf.lean).
Only the last step [integrates in time](../Curvature/Optical/PlaneEnergy/Hodge/Slab.lean),
so no derivative of the lapse appears. All norms are extended.

## Phases on time slabs

There are three phase structures with two signs, and the positive one
has a local and a global version.

* `Dispersive.PhaseFamily` follows [Definition 101.3](../../Blueprint/part15.tex#L2726-L2821)
  on a time slab with arbitrary leaves. Here $Tu<0$ and $b=-(Tu)^{-1}$.
  The conditions (D1) to (D5) are predicates of a set of times.
* `Optical.NormalizedPhase.Phase` from [Definition 84.3](../../Blueprint/part12.tex#L8294-L8339)
  is the case of a product with leaves ℝ³ and a metric lower bound, again with $Tu=-|\nabla u|<0$. The [flow
  on a prefix](../Curvature/Optical/NormalizedPhase/PrefixFlow.lean) and
  the [slice diffeomorphisms](../Curvature/Optical/NormalizedPhase/SliceTransport.lean)
  include the closed and the half-open time interval.
* `Optical.AngularGeometry.PositivePhase` has $Tu=|\nabla u|>0$ and
  angles in an open set of a manifold. Its [base](../Curvature/Optical/AngularGeometry/Slab.lean)
  `NormalSlab` carries only the lapse and the slice metrics on $J\times\Sigma$.
  Vacuum and maximality are separate predicates, since few identities
  need them. `LocalOptics` is the same object in one chart.

Smoothness on the slab is the existence of a local extension at each
included endpoint. All derivatives are taken within the slab, so every
identity also holds on the two caps. `PhaseSlab.OpticalSlab` is the case
$J=[0,S]$ with angles on the sphere. Its section areas and faces are
measures on the whole slab that vanish off the section, which makes
Tonelli and the [coarea formulas](../Curvature/Optical/PhaseSlab/Faces.lean)
available without a choice of charts.

A fixed point carries one tangent space for all angles. Hence angular
derivatives of $N$ need no connection, and `angularD` is an ordinary
derivative on the tangent plane of the sphere. Only the sign of the
phase changes between the first two structures and the third.

## Short null slabs and their leaves

[Definition 96.1](../../Blueprint/part14.tex#L3780-L3981) speaks of the leaves of
a null slab. `ShortNull.Leaf` keeps the embedded realization of a leaf
as data, together with its induced metric. Two realizations of the same
leaf are related by an isometry, and `ShortNull.Leaf.exists_isometry`
proves this. The [half norm on a surface](../Curvature/Optical/ShortNull/Surface/Space.lean)
is the range norm of the closed form for the fourth root of the
Laplacian in a global chart. It is infinite off the range, and
`SurfaceChart.half_eq` shows that it does not depend on the chart.

## The lapse equation and its time derivative

[Lemma 104.11](../../Blueprint/part16.tex#L537-L610) is stated for a vacuum maximal `NormalSlab`,
with the closed time faces. The identities in [`NormalFoliation`](../Curvature/ReferenceLapse/NormalEquation/Block.lean)
hold on open sets of ℝ × X. A slab only has local smooth extensions, so
[`extension_at`](../Curvature/ReferenceLapse/NormalEquation/Extension.lean)
gives an open block with a subset on which the slab data agree, vacuum
and maximality hold, and derivatives within the subset are unique. The
equations are first differentiated on this subset. The result is a
statement about the slices and no longer mentions the extension.

## Levels of a phase as null faces

A level of an optical function is a [null face](../Curvature/Atoms/Sheet/Face.lean) in the
sense of Part 5. The level gets an atlas of slice charts, and
`exists_isometry` shows that two realizations with the same image differ
by a measure preserving diffeomorphism, so the choice of charts does not
matter. [The face measure](../Curvature/Atoms/Sheet/Measure.lean) of Part 5 is
the measure `n dt dA_t` of the coarea formula, and the gradients along
the sections agree.

[Signed phases](../Curvature/Measure/Coarea/Signed.lean) satisfy
`Tu = -σ|du|` with σ = ±1. The function `-σu` is optical with the usual
sign, so all statements about levels are proved once for this function.
The passage to a shorter time interval keeps the level sets, the null
generator and the measures ([Cut](../Curvature/Atoms/Sheet/Cut.lean)).

## Transported caps

The cap operators of [TransportCap](../Curvature/TransportCap/Cap.lean) act on arrays of
components in a Borel orthonormal frame of the slices. The absolute cap
does not depend on the frame, and two frames give signed caps related
by a pointwise isometry of the arrays. The derivative of the symbol
`χ₀ τ (b-1)^p` is computed [once](../Curvature/TransportCap/Symbols.lean) for a factor
`b^v` that is either differentiated or not. The common second norm
compares each symbol with its value [at the centre](../Curvature/TransportCap/Frozen.lean)
of the cap, which leaves the integral as a scalar factor. All constants
depend only on `K`, `K_sh` and the finite set of powers.

## Projections and energies on a fixed face

[Optical/FixedFace](../Curvature/Optical/FixedFace/Projections/Slab.lean) works in the
coordinates `(t,y)` of a face over a plane. `mismatch` is the difference
between the connection on `ℝ ⊕ P` and the projected connection of the
slice. Its length is at most the number of slots times the length of
`∇V`, for all directions of the slab. The flux of the current through
the face uses [the cylinder frame](../Curvature/Optical/FixedFace/Current/CylinderFrame.lean).
The metric on the face is the metric of the sections, transported by the
generator, so the derivative of a section gradient along `nL` has the
error `-nχ·d_P f` ([Gradient](../Curvature/Optical/FixedFace/Ordinary/Gradient.lean)).

## Short arcs and frozen angles

[`ShortPair α ν`](../Curvature/Optical/Buffer/ShortArc.lean) contains two distinct
directions with chord at most 1/64. The great circle `arc` through them is
defined for all real parameters, with its parallel frames. A
[`SlabArray`](../Curvature/Optical/Buffer/SlabArray.lean) is an array on
`[0,S] × ℝ³ × S²`, Borel at each fixed angle and continuously differentiable
in the point and the angle at each time. Its spatial and angular
derivatives bound the change of the array along the arc with the
constant `freezeConst`, on faces and on sections.

## Cuts of the product slab

[A window](../Curvature/ProductSlab/Basic.lean) of the product slab is a closed
subinterval of positive length. All norms, faces and tests of Part 16 take the
window as an argument, so a restriction does not change the ambient product.

* `Framed.Cut`, `Framed.Coefficients`, `Data.Balance`, `Data.Sections` and
  `Data.Multiplier` in [Cut](../Curvature/ProductSlab/Cut.lean) are the separate
  hypotheses. The coefficient norm is a sum of slice norms for an intersection.
* `Data.Balance` is an identity of extended reals. It is only assumed on
  sublevels of a phase. [The full strip](../Curvature/ProductSlab/CapBalance.lean)
  follows since the support of a test lies below one level.
* `Data.cap_balance` gives finite energies and fluxes, continuity in time and
  the face bound. The norms in [Norms](../Curvature/ProductSlab/Norms.lean) are finite for each test.
* `Multiplier.restrict` moves the multiplier bound from the full product to a
  window. It subtracts the constant value at infinity and cuts off in time.

[The normal wave system](../Curvature/Wave/Normal/System.lean) has the blocks for
$(u,\partial_tu,D_xu)$. Its bounds only use the lapse and comparison bounds.
[The coercive extension](../Curvature/Wave/Normal/Extension.lean) makes them
global on $\mathbb R^4$. [Cone fields](../Curvature/Wave/Normal/ConeFields.lean)
assign a class to each time slice of a relative cone and represent a
distribution through the time integral of the slice pairings.

## Common charts and the massless energy

[The massless energy](../Curvature/ProductSlab/MasslessEnergy.lean) holds for real and
complex tests on a window. All sizes are sums of real and imaginary
parts in `ℝ≥0∞`, so finiteness is a conclusion. The bracket of the wave
operator with a frame vector is a sum of terms in divergence form and of
products with the connection. They are estimated by the face bound and by
the screen part of the Hessian. The equation for the acceleration removes
the second time derivative from the estimate.

[`CommonChart`](../Curvature/ProductSlab/Completed/Chart.lean) collects the hypotheses
with one constant for the chart and the coefficients. The balance is assumed on each
strip between two times of a face, which is stronger than the balance on
the window. The restriction to a smaller window keeps all constants.

[Compact data](../Curvature/ProductSlab/Completed/CompactEstimates.lean) are estimated on the full
window. [Cone waves](../Curvature/Wave/Normal/ConeWave.lean) for the normal metric are solved back to the
first time and then forward, so the support condition holds on both sides of the given time.
[Uniqueness of paths](../Curvature/ProductSlab/Completed/PathUnique.lean) compares two solutions in possibly
different completions of the same energy space.

## Half-order norms on a cap section

[The bundles](../Curvature/Optical/FixedFace/Cap/Bundle.lean) over the initial section
of a fixed face are described by smooth orthonormal frames of a trivial
bundle and the components of a section. This gives the norms of order one
half for the second form, the cylinder form and the screen fields, with
constants independent of the frame. Multiplication by the coframe is bounded by
[one multiplier estimate](../Curvature/Optical/FixedFace/Cap/Multiplier.lean) for
the components.

[The first energy of the second form](../Curvature/Optical/FixedFace/Cap/Energy.lean)
has one constant for both bulk measures. The incoming derivatives of the
screen part use the generator equation on the closed slab. They need no
limit at the caps.

## Ordinary energy and broad inputs

[`Charts.ordinaryEnergy`](../Curvature/Optical/FixedFace/Ordinary/Energy.lean) contains
the fourteen terms of the estimate for one face and one bulk measure. The
prefix of a face has the same fields, so one theorem covers all shorter
times. The curvature sizes do not depend on the orthonormal screen frame.
[`BroadInputs`](../Curvature/Optical/FixedFace/Broad/Inputs.lean) imposes the ordinary
bounds on every face of both phases in every round orthonormal
identification. Its essential suprema agree with suprema because the
norms along the rays are continuous.

[`FaceDirection`](../Curvature/Optical/FixedFace/Broad/Direction.lean) fixes one angle and level of a broad face
and one tangent direction. The [ordinary estimates](../Curvature/Optical/FixedFace/Broad/Ordinary.lean) have
one constant for all directions and prefixes. The transfer to another face covers every subset of the face.

[The first energy traces](../Curvature/Optical/FixedFace/Traces/First.lean) and the bounds on
[the normalized face](../Curvature/Optical/FixedFace/Traces/Norms.lean) have constants that depend only on the
metric comparison, not on the rank of the tensor. All sizes are in `ℝ≥0∞`, so finiteness is not assumed.

## Prepared buffers and angular caps

[`PreparedBuffer`](../Curvature/Optical/Buffer/Prepared.lean) contains the five groups of
fields of the preparation. The affine identity of the seed outside a ball and
the exterior record are theorems. [`AngularCap`](../Curvature/Optical/Buffer/AngularCap.lean)
adds the cutoffs and the family of powers for the angular estimates.
[The symbol estimates](../Curvature/Optical/Buffer/SymbolEstimates.lean) are a structure
with constants common to all centres, radii, times and levels.
[Target caps](../Curvature/Optical/Buffer/TargetCap.lean) use the coordinates of one
fixed direction for the faces of all angles in the cap.

[`AngularPrefix`](../Curvature/Optical/Buffer/Angular/Prefix.lean) joins the buffer to a slab with broad inputs.
The two slabs are identified by equality of the fields on the closed slab. The angular
[ray coefficients](../Curvature/Optical/Buffer/Angular/RayCoefficients.lean) use this identification.
[Shifts](../Curvature/Optical/Buffer/ShiftIntegral.lean) of a level have one integral bound for all levels, and
[half-order norms](../Curvature/Optical/Buffer/HalfComparison.lean) on neighbouring sections are compared through it.

## Signed phases on a normal product

[`FixedPhase`](../Curvature/Optical/SignedPhase/Basic.lean) is a phase of either sign on a temporal slab with a
normal product. The optical map of every slice is a diffeomorphism onto the target of the angle, and
the bounds concern the null lapse, its angular derivative and the angular Gram form. The adapted
null slabs and their charts are [theorems](../Curvature/Optical/SignedPhase/Leaf.lean).
[The restriction](../Curvature/Optical/SignedPhase/Restrict.lean) to a shorter closed interval uses the time cut,
whose charts have a boundary.

## The initial optical cap

[`InitialCap.Slice`](../Curvature/Optical/InitialCap/Fields.lean) consists of the physical
and the auxiliary pair, the seed and the lapse. The optical fields are
functions of the direction and the point on the open set where the seed has
nonzero gradient. A `Section` parametrizes a level by a plane.
At size zero [every field is explicit](../Curvature/Optical/InitialCap/Affine.lean).
[The norm comparison](../Curvature/Optical/InitialCap/Norms.lean) between intrinsic and
Fourier norms allows infinite values.

[The Cauchy data](../Curvature/Optical/InitialCap/Cauchy.lean) of the prepared scalar satisfy the signed formula.
[The preparation](../Curvature/Optical/InitialCap/Preparation.lean) makes its choices before the input.
[Cap defects](../Curvature/Optical/InitialCap/CapDefects.lean) hold for every lapse and frame on the cap,
with the balls and the whole plane treated by the same area comparison.

[The cap estimates](../Curvature/Optical/InitialCap/Expansion.lean) of the defects and
[of the evolution fields](../Curvature/Optical/InitialCap/Evolution.lean) hold on every plane section. [`CommonCap`](../Curvature/Optical/InitialCap/Slab/CommonCap.lean) joins
a prepared buffer with the [transported graphs](../Curvature/Optical/InitialCap/Slab/GraphRecord.lean) of both signs on the same product.
The graphs have one orientation, which is not related to the frame of the buffer.
[First angular derivatives](../Curvature/Optical/Buffer/Angular/First.lean) on a prepared face follow from the broad estimate in
the reflected labels, with a constant depending only on the constants of the prefix.

## Cap inputs and centre rays

[`FixedInput`](../Curvature/Optical/Buffer/FixedInput.lean) adds the cut weights, the amplitude `c = -□u` and the
linearized chords to a buffer input. [Finite families of caps](../Curvature/Optical/Buffer/CapFamilies.lean) are integrals with a
bound for the multiplicity. The ray input is split into the fields used by most callers and the last
scalar estimate, which is proved later from the same fields.

## Oscillatory integrals on exterior slices

[The slice estimate](../Curvature/Optical/Lapse/FixedExterior/Spatial.lean) bounds a phase operator on an open set of the
slice by four integrations by parts in one coordinate and Schur's test for the Gram kernel. It needs
no lower bound for the frequencies in the annulus and no regularity in time.

## Impulses on the homogeneous graph

[The impulse data](../Curvature/ProductSlab/Impulse/Operators.lean) act between a separable space of spectral pairs and the
completed graph space. Position, velocity and residual are distributions on the open slab with
representatives given by continuous paths, and the operators at every time are inverted by the
comparison at the caps. [Cut paths](../Curvature/ProductSlab/Impulse/CutPath.lean) integrate over the birth
time, and the classes of their restrictions to a cylinder are Bochner integrals of the cut classes.

[The test identities](../Curvature/ProductSlab/Impulse/Integrated.lean) of an impulse hold on the open cylinder, and
[the frame maps](../Curvature/ProductSlab/Impulse/FrameMaps.lean) are one continuous linear map for each label.
[Short data](../Curvature/ProductSlab/Impulse/ShortData.lean) join the impulse data and the atom data on one chart.

## Bands, atoms and null forms

[`Product`](../Curvature/ProductSlab/Atoms/Product.lean) is a framed normal product with two signed phases on an interval that may
have length zero. [The band bounds](../Curvature/ProductSlab/Atoms/Bands.lean) hold for every partition and every Borel amplitude.
[The atom data](../Curvature/ProductSlab/Atoms/Data.lean) use a real Banach space with a dense core of smooth annular
pairs. The local derivative maps are defined on boxes and
[agree with the weak derivatives](../Curvature/ProductSlab/Atoms/Weak.lean) by density.
[The null form](../Curvature/ProductSlab/Atoms/NullForm/Slab.lean) is defined on every smooth framed slab for functions with a
weak spatial gradient. [Its pairings](../Curvature/ProductSlab/Atoms/NullForm/Divergence.lean) with compact tests have one majorant
in time. [Birth representations](../Curvature/ProductSlab/Atoms/Births.lean) are integrals over one initial point and an
interval of birth times.

## Signed faces of a uniform product

[`SignedFaces`](../Curvature/Optical/SignedFaces/Basic.lean) are the two signed phases on a uniform normal product with their
fixed signed data. [The face chart](../Curvature/Optical/SignedFaces/Chart.lean) is any chart of a face with comparable metric, and
[its trace record](../Curvature/Optical/SignedFaces/Traces.lean) is the general record of the fixed face estimates. The optical fields are
[closed fields](../Curvature/Optical/SignedFaces/Fields.lean) on the slab, given by the frame formulas also at the caps.
[Their lengths](../Curvature/Optical/SignedFaces/Readers.lean) agree with the ones of the record, first inside and then at
the caps by continuity. [Section area and face measure](../Curvature/Optical/SignedFaces/Comparison.lean) are intrinsic.
[The curvature quintuple](../Curvature/Optical/SignedFaces/Quintuple.lean) uses an oriented frame with first vector T and last vector
V. [A change of labels](../Curvature/Optical/PlaneEnergy/Relabel.lean) which preserves the metric, the lapse and the time connection
preserves all plane energies.

## Sections, short null slabs and traces

[The critical embeddings](../Curvature/Optical/Section/Critical/Embeddings.lean) on sections of slices are inequalities of
extended norms, for arrays and for [mixed tensors](../Curvature/Optical/Section/Critical/MixedTensor.lean) with their metric length.
[The embedding on a short null slab](../Curvature/Optical/ShortNull/Sobolev/SlabSix.lean) uses a cutoff in the section and
compares the charts. [The traces for a fixed phase](../Curvature/Optical/ShortNull/Traces/Fixed.lean) hold for both signs and all
angles with constants from the two planar inequalities.

## Shear on prepared faces

[The normal derivatives](../Curvature/Optical/Buffer/Angular/NormalGradient.lean), [the shear derivatives](../Curvature/Optical/Buffer/Angular/ShearDerivatives.lean) and
[the exterior shear](../Curvature/Optical/Buffer/Angular/ExteriorShear.lean) have constants chosen before the prefix. The
exterior statement holds for every prepared buffer.
[The common record](../Curvature/Optical/Buffer/Assembly/Record.lean) of the graphs, the broad charts and the buffer contains the
orientation of the graphs as a field. It gives an angular prefix from the cap rows and the bound for the ray.
[The assembly](../Curvature/Optical/Buffer/Assembly/Input.lean) adds the actual cap size and the thresholds of the sharp theorem.

## Fixed cap products

[Tensor powers](../Curvature/Optical/CapProducts/TensorPowers.lean) of the normal differences are treated as scalar caps with a
polynomial loss in the order. [The fixed cap products](../Curvature/Optical/CapProducts/Fixed.lean) are sums over these powers,
and [the ray data](../Curvature/Optical/CapProducts/RayData.lean) extend them to Borel amplitudes.

[The weighted sources](../Curvature/Optical/CapProducts/WeightedSources/Estimate.lean) use one ray constant for all data below a fixed size.
[The phase transport](../Curvature/Aggregation/PhaseTransport/Statement.lean) lowers tensors with the spacetime metric and takes the
weight as a part of the datum. [The global symbols](../Curvature/Optical/Buffer/Angular/GlobalSymbols.lean) of an angular prefix have constants for
every order, chosen before the prefix and before the constant of the ray excess.
[The torsion one-forms](../Curvature/Optical/Buffer/Heat/OneForms.lean) are bounded by the size of the prefix for all angles in a cap.

## Null faces inside short null slabs

[A null face](../Curvature/Optical/ShortNull/Faces/Chart.lean) over the full time interval of a short null slab has the
generator, the sections and [the measure](../Curvature/Optical/ShortNull/Faces/Measure.lean) of the slab. The scalar trace of the face is the
half norm of the section. [The leaf traces](../Curvature/Optical/SignedFaces/Predicates/Conditions.lean) for a fixed phase then give the
conditions (H2)–(H5) of a face family with the constant of the fixed traces.
[The first energies](../Curvature/Optical/SignedFaces/Energies.lean), [the normal traces](../Curvature/Optical/SignedFaces/NormalTrace.lean) and
[the frame Hessian](../Curvature/Optical/SignedFaces/Hessian.lean) of the signed faces hold on every closed restriction.

## Limits of smooth waves

[The path limits](../Curvature/ProductSlab/Completed/Completion.lean) of smooth waves on a common chart are stated for the energy space
and for the graph space. The limit fields satisfy the equation in distributions, and the
face pairs are uniformly Cauchy. [The traces of the limit](../Curvature/ProductSlab/Completed/FaceLimit.lean) on the faces depend only on the class
of the limit, and their derivatives are the uniform limits of the smooth ones.

[The region data](../Curvature/ProductSlab/Regions/Data.lean) take the whole slab as a region with generator zero.
[The source arrays](../Curvature/ProductSlab/Sources/Arrays.lean) and [the reference data](../Curvature/ProductSlab/Sources/Reference.lean) of a product slab use
the lists of the connection equations. [The spectral impulses](../Curvature/ProductSlab/Impulse/SpectralImpulses.lean) have
extended norms, and [the corrected wave](../Curvature/ProductSlab/Impulse/Correction.lean) is characterised by existence and uniqueness.

## Optical faces and signed prefixes

[One optical face](../Curvature/FIO/Face/Basic.lean) is a chart over a buffer slab at a fixed angle. A single phase is the constant family.
[Its null slab](../Curvature/FIO/Face/NullSlab.lean) has the product density of the chart, and
[the mixed products](../Curvature/FIO/Face/Mixed.lean) hold for functions with values in `[0,∞]`.
[The signed prefix](../Curvature/Aggregation/SignedPrefix/Basic.lean) keeps the cap unsigned and stores the sign in the phase.
Its charts are smooth in the angle, stated through vectors in the plane orthogonal to ω.
[The canonical fields](../Curvature/Optical/HessianProjection/Setting.lean) of Part 14 are defined on a normal product and agree with the
null setting. [The transported faces](../Curvature/Optical/Alignment/Face.lean) treat S = 0 as a separate record of the first jet.

[The traces of a limit](../Curvature/ProductSlab/Completed/FaceLimit.lean) on a level are defined by one pairing with tangent fields. Uniqueness
follows from the density of these fields. [The fixed-face data](../Curvature/Strichartz/FixedFace/Data.lean) are a proposition about an existing
normal product. The Sobolev inequality is required for tensors of every type, and the scalar completion follows with the same constant.

[The nonaffinity](../Curvature/FIO/Face/NormalD.lean) of an optical face has a pointwise normal derivative on the closed slab. The slice gradient of
[the extended shear](../Curvature/FIO/Face/Shear.lean) is proved for smooth fields of one slice, caps included.

[The waves on a common chart](../Curvature/ProductSlab/Completed/WaveBounds.lean) have norms on the faces defined as the infimum over
[weak pairs](../Curvature/ProductSlab/Completed/FacePairs.lean) of the local trace, which are unique. The second time derivative is a function
[proved to be the weak derivative](../Curvature/ProductSlab/Completed/WaveSecond.lean) of the velocity.
[The evolution operators](../Curvature/ProductSlab/Evolution/Operators.lean) are bounded in the coordinate norms with a constant that contains
the metric slope. The geometric bounds do not contain it.

[The regions between two times](../Curvature/ProductSlab/Regions/Currents.lean) use the divergence of the slab restricted to the closed interval,
one-sided at the caps. It is the divergence of the product at all inner times.

[The levels of a phase](../Curvature/Optical/PhaseLevels.lean) are null hypersurfaces in every slab chart. The radical of the metric on the tangent
space is the span of the ray direction.

[The traces on the caps](../Curvature/ProductSlab/Completed/CapTrace/Trace.lean) are stated for one leaf and one level. [A bridge](../Curvature/ProductSlab/Completed/CapTrace/Selected.lean)
transfers them to the records of the selection.

[Two slabs that agree on a common prefix](../Curvature/Strategy/RowAgreement/Slab.lean) have the same connection, curvature and second form there. The
derivatives at the last time are one-sided in one slab and may be two-sided in the other. For smooth functions both are equal.

[The angle functions of two normals](../Curvature/Optical/HessianProjection/AngleFunctions.lean) are stated on a general normal product with two
phases. [The null currents](../Curvature/Optical/HessianProjection/NullCurrents.lean) are stated there too, for complex fields. A complexified vector
field is the pair of its real and imaginary part.

[The angular products](../Curvature/Aggregation/AngularProducts/Field.lean) of a signed prefix are one structure for all centres. The choices of a
cap and of an ordered pair of caps are separate types, so every statement about pairs is symmetric by construction.

[The compact adjoint](../Curvature/Aggregation/GeometricRows/Adjoint.lean) of the first Gram identity is proved for general annular weights. The
symbols are smooth on the product of the closed caps only, since the inverse factors need the separation of the caps. The identity holds
on the slab for each pair of frequencies, and Fubini gives the pairing. [For a cap pair](../Curvature/Aggregation/GeometricRows/Compact.lean) the
gap of the closed caps is bounded below by a multiple of the square of the separation.

[The transfer to two caps](../Curvature/Aggregation/CapTransfer/Transfer.lean) is one lemma for every s-finite measure on the closed slab. The
volume of the slab and the volume of a slice are its instances, and on a slice the arrays only have to be Borel there.

[The coefficient slots](../Curvature/Aggregation/AngularSlots/Products.lean) take all arrays in one Borel orthonormal frame, where a covector and
the raised vector have the same entries. Two coefficients on one cap are estimated together, also those that stand outside both caps.

[A pair of caps on a signed prefix](../Curvature/Aggregation/PreparedPair/Datum.lean) is one structure, and the opposite order is a datum with the
same prefix. Every estimate for one order therefore gives the other one.

[Sums of separated terms](../Curvature/Aggregation/GeometricRows/Expansion.lean) are a small calculus for rows in two normals. An expansion of
degree d is a finite sum that is fixed before the point, and expansions are closed under sums and products. The
[table of degrees](../Curvature/Aggregation/GeometricRows/Degrees.lean) and the [bounds of its rows](../Curvature/Aggregation/CoefficientBounds/GeometryRows.lean) follow from
this calculus without a case for every monomial.

[Rows for the slab and its slices](../Curvature/Aggregation/CompactEstimates/MeasurePairing.lean) are proved once for every measure with the two cap
bounds. The volume of the slab and the volume of a slice are instances, so the bulk rows and the endpoint rows share their terms.

[One spatial current](../Curvature/Aggregation/CompactSpatial/Adjoint.lean) treats the sum of both orders on the slab and on every slice. It contains no
derivative in time, so the two time faces need no separate argument.

[The signed angular form](../Curvature/Aggregation/OrientedGram/CrossForm.lean) applies the coarea row to λ⁻¹h, which is zero at the origin. Its radial
transform with multiplier one is the transform H of the angular lemma at every level and every angle, including the exceptional ones.

[One angular input](../Curvature/Aggregation/PrefixAngular/Main.lean) serves every frequency. The shear representatives of two records on one buffer agree
at every point, since the split has a uniqueness theorem.

[The assembled error](../Curvature/Aggregation/AssembledError/Theorem.lean) is stated for a second countable three-manifold and the constant of the text. The
[lapse in the coarea formula](../Curvature/Aggregation/AssembledError/CoareaCore.lean) is a separate statement for Borel sets of times.
