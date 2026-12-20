# Geometry and the two boundary caps

## Checked results

Each file below is a module under `Curvature.Geometry`. Declarations live in
`Curvature`, `Curvature.Chart`, `Curvature.Atlas`, `Curvature.SmoothMetric` or `Curvature.Observer`. The table distinguishes a complete lemma from
the part of a larger argument proved in the file.

| Module | Blueprint | Checked scope |
|---|---|---|
| [LocalInverse](../Curvature/Geometry/LocalInverse.lean) | [10.5, `st:xb-010:smooth-local-inverse`](../../part02.tex#L7034-L7083), schedule 26 | `smoothLocalInverse` gives one open partial homeomorphism with a smooth inverse on its entire target. The injective, linear equivalence and determinant variants cover the finite-dimensional criteria, including dimension zero. |
| [CapJets](../Curvature/Geometry/CapJets.lean) | [`st:xb-001:smooth-local-composition`](../../part01.tex#L279-L319), [`st:fm029-2:half-space` (1)](../../part05.tex#L8611-L8659) | `smoothLocalComposition` composes subtype extensions. `ambientJet_eq`, `halfSpaceJets_eqOn` and `closedSlabJets_eqOn` prove ordinary jet uniqueness, with unrestricted ambient inputs at both caps. `singleton_jet_nonunique` verifies the obstruction to using singleton values alone. |
| [Covariant](../Curvature/Geometry/Covariant.lean) | [`st:geometry:tensor-derivative`](../../part02.tex#L8013-L8050), `sc:geometry:covariant-tensor` | `slotAction_apply` and `covDeriv_apply` prove the input-slot formula for all covariant ranks. `covJet_succ` prepends one direction. `contDiffOn_covJet` and `covJet_eqOn` give smoothness and extension independence for a smooth field and smooth connection coefficients in a chart. |
| [Christoffel](../Curvature/Geometry/Christoffel.lean) | [`sc:geometry:levi-civita`](../../part02.tex#L7872-L7895), `sc:geometry:christoffel` | `IsMetricOn.smooth_inverse` and `smooth_christoffel` give smoothness in an open chart. `christoffel_lower`, `christoffel_symm`, `compatible`, and `christoffel_unique` prove the formula, symmetry, compatibility and uniqueness of the coefficients. `IsMetricOn.covJet_eqOn` uses each metric extension's own connection. |
| [Curvature](../Curvature/Geometry/Curvature.lean) | [`st:geometry:curvature-def`](../../part02.tex#L8159), [`sc:geometry:curvature-components`](../../part02.tex#L8211-L8221), [`st:zp-s208:cap-jets`](../../part20.tex#L4921) | `curvatureOp_apply` and `curvature_apply` implement the chart formula with the manuscript's slot order. `IsMetricOn.smooth_curvatureJet` and `IsMetricOn.curvatureJet_eqOn` prove smoothness and extension independence at every order, including the original face. |
| [ChartChange](../Curvature/Geometry/ChartChange.lean) | [`sc:geometry:connection-transition`](../../part02.tex#L7892), [`st:fm203-1:isometry`](../../part19.tex#L7957-L8051) | `MetricPullbackOn.invertible` and `christoffel_map` prove invertibility of the differential and the inhomogeneous connection rule under a smooth equal-dimensional pullback on the allowed side. |
| [TensorTransport](../Curvature/Geometry/TensorTransport.lean) | [`st:geometry:tensor-derivative`](../../part02.tex#L8013-L8050), [`st:zp-s208:cap-jets`](../../part20.tex#L4921) | `MetricPullbackOn.covJet_map` transports all covariant derivatives of a covariant tensor through every slot. |
| [CurvatureTransport](../Curvature/Geometry/CurvatureTransport.lean) | [`st:fm203-1:isometry`](../../part19.tex#L7957-L8051) | `MetricPullbackOn.curvatureOp_map`, `curvature_map` and `curvatureJet_map` give the curvature identities in open representatives, including a face mapped into the target interior. |
| [VectorFields](../Curvature/Geometry/VectorFields.lean) | [`st:geometry:connection-def`](../../part02.tex#L7849), [`st:geometry:curvature-tensor`](../../part02.tex#L8211) | The chart vector derivative satisfies the connection laws, torsion and metric identities. `MetricPullbackOn.vectorDeriv_map` gives the transition rule. `curvatureOp_eq_commutator` identifies the component formula with the commutator using mathlib's bracket. |
| [Observer](../Curvature/Geometry/Observer.lean) | [`st:fm010-1:observer-frame`](../../part02.tex#L7687-L7709), [`st:geometry:observer-def` (1)](../../part02.tex#L7711) | `LorentzFrame.adapt` gives a frame with the prescribed timelike unit vector. `spatial_span`, `ortho` and `observer_pos` identify the orthogonal complement and prove positivity. |
| [Contraction](../Curvature/Geometry/Contraction.lean) | [`st:geometry:observer-def` (2)](../../part02.tex#L7711), [`st:zp-s208:observer-norms`](../../part20.tex#L7749) | `OrthoFrame.contract_eq_sum`, `contract_nonneg` and `contract_eq` give the inverse-matrix contraction, positivity and basis independence for every covariant rank. `LorentzFrame.observer_contract_map` transports squared lengths with the observer. |
| [MetricExtension](../Curvature/Geometry/MetricExtension.lean), [ComponentExtension](../Curvature/Geometry/ComponentExtension.lean) | [`st:zp-s208:cap-jets`](../../part20.tex#L4921-L4994) | `exists_metric_extension_of_entries` gives an open smooth metric extension of the same signature from individual component extensions. `Form.eventually_congruent` proves local constancy of signature directly. |
| [ManifoldMetric](../Curvature/Geometry/ManifoldMetric.lean) | [`st:coarea:conventions` (C1)](../../part06.tex#L5102), [`st:zp-s208:cap-jets`](../../part20.tex#L4921) | `chartD`, `chartMetric` and `chartMetric_map` connect a bilinear field on mathlib tangent spaces to the chart model. `exists_metricRepresentative` supplies the metric extension from the coordinate hypotheses. |
| [ManifoldJets](../Curvature/Geometry/ManifoldJets.lean), [Ambient](../Curvature/Geometry/Ambient.lean) | [`st:zp-s208:cap-jets`](../../part20.tex#L4921), [`st:fm203-1:isometry`](../../part19.tex#L7957-L8051), [`st:ff001-1:observer`](../../part01.tex#L1335) | `SmoothMetric.jet` computes a tensor on the full manifold tangent space. `jet_eq`, `jet_on`, `jet_map` and `differential_invertible` give the compatible chart formulas and isometry identities. `observerSq_nonneg` and `observerSq_map` give positivity and transport with the observer. |
| [HalfSpaceInverse](../Curvature/Geometry/HalfSpaceInverse.lean) | [`st:fm029-2:half-space` (2)](../../part05.tex#L8611-L8659) | `halfSpace_sign`, `halfSpaceInverse` and `euclideanHalfSpaceInverse` prove the inverse preserves the face and the allowed side, using strict monotonicity on transverse lines. |
| [Ricci](../Curvature/Geometry/Ricci.lean), [Intrinsic](../Curvature/Geometry/Intrinsic.lean) | [`st:geometry:ricci-def`](../../part02.tex#L8292), [`st:fm203-1:isometry`](../../part19.tex#L7957-L8051) | `ricci` traces the endomorphism $u \mapsto R(u,v)w$. `scalarCurvature` traces the raised-index operator. `SmoothMetric.ricciJet`, `scalar`, `VacuumOn` and `Vacuum` give the geometric definitions, with chart and transport formulas. |
| [Bianchi](../Curvature/Geometry/Bianchi.lean) | [`sc:geometry:algebraic-bianchi`](../../part02.tex#L8245-L8290) | `SmoothMetric.mixed_eq` and `lower_mixed` identify the vector curvature with the lowered tensor. `four_swap_first`, `four_swap_last`, `pair_symmetry` and `first_bianchi` prove the identities on actual tangent spaces. |
| [RicciFrames](../Curvature/Geometry/RicciFrames.lean) | [`st:geometry:ricci-frames`](../../part02.tex#L8310-L8348) | `IsMetricOn.ricci_eq_sum`, `scalar_eq_sum` and `SmoothMetric.signed_traces` give the component and frame identities. `SmoothMetric.ricciValue_symm` and `ricciValue_on` supply symmetry and smooth chart representatives, using `IsMetricOn.smooth_ricci`. |
| [Atlas](../Curvature/Geometry/Atlas.lean), [MetricAtlas](../Curvature/Geometry/MetricAtlas.lean), [Riemannian](../Curvature/Geometry/Riemannian.lean) | [`st:xb-010:chart-differential`](../../part02.tex#L6755-L6915), schedule 50 | `Atlas.differential`, `coordinateBasis`, `coordinate_deriv` and `transition_apply` cover maximal-atlas coordinates. `smoothEntries_iff_riemannianMetric` proves equivalence to the mathlib structure, using `bounded_unit` and the preferred trivialization. |
| [Bracket](../Curvature/Geometry/Bracket.lean) | [`st:xb-010:chart-bracket`](../../part02.tex#L6917-L6989), schedule 51 | `Atlas.chart_bracket`, `chart_bracket_sum` and `bracket_action` give the coordinate difference, the sum on a finite basis and the scalar commutator on an open domain. |
| [InverseMetric](../Curvature/Geometry/InverseMetric.lean) | [`st:geometry:inverse-metric`](../../part02.tex#L7639-L7685), schedule 55 | `IsMetricOn.smooth_inverse_entry`, `inverse_deriv`, `cometric_deriv` and `inverse_entry_deriv` prove smoothness and differentiation, including the double sum. `SmoothMetric.invertible`, `inverse_map` and `inverse_entry` handle coordinate independence. |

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
[the separate spectrum lemma](../../part05.tex#L8659).

## Keep directions ambient

A covariant rank `q` field has chart representatives `E → E [×q]→L[ℝ] ℝ`.
The tensor derivative is the ordinary derivative minus the sum of the connection
actions on its inputs. To implement the sum, differentiate simultaneous substitution
of linear maps into the tensor at the identity, with the same infinitesimal map
in each position. The result is a continuous bilinear operator on an endomorphism
and a tensor. The next derivative acts on every input, including earlier
differentiation directions. The chart curvature evaluates on `(u,v,z,w)` as
`g (R(u,v)w) z`, so `curvatureJet g j` has rank `4 + j`.

For the [time charts](../../part20.tex#L4443-L4499) the clock is a real coordinate on
the subtype. The upper endpoint chart reverses its direction. In [the boundary
convention](../../part06.tex#L5102-L5140), chart components have actual smooth
extensions to ambient open neighbourhoods. The half-space has
`ModelWithCorners.uniqueDiffOn`. For product coordinates,
`(uniqueDiffOn_Icc hab).prod hΩ.uniqueDiffOn` works for `a < b` and open spatial
domain `Ω`. Either argument gives equality of the ordinary derivatives of the
extensions on the whole allowed side. Induction therefore gives the same
covariant jets. No equation off the original side enters this argument.

For a singleton cut, restrict the already computed jets of the containing
development, or supply the local extensions and their agreement data as in
[79.10](../../part11.tex#L9564). A singleton value cannot determine a time derivative.
Likewise, restricting a curvature jet to a leaf changes its base point to
`j_s p` and retains every slot on `TangentSpace I (j_s p)`. A pullback by
`dj_s` in the input slots would lose the normal components required by
[the prescribed estimate](../../part01.tex#L1890-L1932).

## Manifold integration and remaining obligations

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
  [chart API](../.lake/packages/mathlib/Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean#L481)
  the extended chart target already has unique differentiability.
* The smooth metric condition `IsMetricOn` uses an invertible continuous map to the
  dual. This treats either signature. Mathlib's
  [metric compatibility predicate](../.lake/packages/mathlib/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Metric.lean#L155)
  starts with fibre inner products. It cannot itself impose the Lorentzian
  Levi-Civita condition. Use the Lorentzian form for the connection and the
  positive observer form of [Part 20](../../part20.tex#L7749-L7807) for the size.
  Spatial sizes instead use the induced positive metric.
* Remaining geometry includes mixed tensor derivatives, a global connection on all
  open subsets, the clock and second-form identities, and geometric
  measures. The curvature hierarchy above covers fully covariant slots.
* The geometric constructions used in the theorem statements must come from the
  data and the actual metric. The [construction](../../part01.tex#L1586-L1625)
  assumes finiteness at every initial order. The [given-development estimate](../../part01.tex#L1890-L1932)
  starts from a prescribed admissible development and uses order-specific
  finiteness. Neither theorem follows from the chart lemmas alone.
