# Geometry and the two boundary caps

## Checked results

Each file below is a module under `Curvature.Geometry`. Declarations live in
`Curvature` or `Curvature.Chart`. The table distinguishes a complete lemma from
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
* The chart results above still require gluing on the manifold, mixed tensors, and measure theory before they can supply the
  manifold statements in full. An isometry taking a face to an interior cut
  requires the full ambient differential as in [132.6](../../part19.tex#L7957-L8051).
* The geometric constructions used in the theorem statements must come from the
  data and the actual metric. The [construction](../../part01.tex#L1586-L1625)
  assumes finiteness at every initial order. The [given-development estimate](../../part01.tex#L1890-L1932)
  starts from a prescribed admissible development and uses order-specific
  finiteness. Neither theorem follows from the chart lemmas alone.
