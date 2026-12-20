import Curvature.DivCurl.Components.Derivative
import Curvature.DivCurl.Algebra

/-!
# Transport of the hypersurface identities to the spatial manifold

The data in `st:weighted-divcurl:components` may meet a spacetime face.
The chart hypotheses below are exactly the local metric and second-form
agreements, ambient slot comparison and pointwise vacuum input needed
from `st:fm206-1:boundary-geometry`. The chosen frame is common to the
components, the covariant derivative and the norms.
-/

noncomputable section

open Module Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace Curvature.DivCurl.MaximalVacuum
open Hypersurface Atlas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o) {p : M}
    {χ : OpenPartialHomeomorph M E} {s : Slice E (E × ℝ)}

local notation "I" => 𝓘(ℝ, E)

theorem frame_in_chart (b : Frame h.spatial p)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hm : s.h = coefficients χ (inducedField I J j g)) :
    let e := b.val.map (differential hχ hp).toLinearEquiv
    ∀ a c, s.h (χ p) (e a) (e c) = if a = c then 1 else 0 := by
  intro e a c
  rw [hm, coefficients_apply hχ hp]
  have hD (i) : (differential hχ hp).symm (e i) = b.val i :=
    (differential hχ hp).symm_apply_apply _
  rw [hD, hD]
  exact b.property a c

theorem k_in_chart (b : Frame h.spatial p)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hb : s.b (χ p) = coefficients χ h.k (χ p)) :
    Local.second s (χ p) (b.val.map (differential hχ hp).toLinearEquiv) = h.kBlock b := by
  ext i l
  rw [Local.second, Matrix.of_apply, hb, coefficients_apply hχ hp, h.kBlock_apply]
  have hD (a) : (differential hχ hp).symm
      (b.val.map (differential hχ hp).toLinearEquiv a) = b.val a :=
    (differential hχ hp).symm_apply_apply _
  rw [hD, hD]

/-- Lift the maximality assumption throughout a neighbourhood of the
point. This justifies differentiating the zero trace on the slice. -/
theorem mean_eventually_zero {x : E} (hχ : χ ∈ maximalAtlas I ∞ M) (ht : x ∈ χ.target)
    (hx : x ∈ s.U) (hm : s.h = coefficients χ (inducedField I J j g))
    (hb : s.b =ᶠ[𝓝 x] coefficients χ h.k) :
    s.mean =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [χ.open_target.mem_nhds ht, s.metric.isOpen.mem_nhds hx, hb]
    with y hy hu he
  obtain ⟨q, hq, rfl⟩ := χ.surjOn hy
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim q
  let e := b.val.map (differential hχ hq).toLinearEquiv
  rw [s.mean_eq_sum hu e (h.frame_in_chart b hχ hq hm)]
  have heq : Local.second s (χ q) e = h.kBlock b := h.k_in_chart b hχ hq he
  exact (Finset.sum_congr rfl fun i _ ↦
    (congrArg (fun A : Block ↦ A i i) heq).trans (h.kBlock_apply b i i)).trans
    (h.k_trace q b)

theorem intrinsic_in_chart (b : Frame h.spatial p)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hm : s.h = coefficients χ (inducedField I J j g)) :
    Local.intrinsic s (χ p) (b.val.map (differential hχ hp).toLinearEquiv) =
      curvature h.spatial b := by
  funext a c k l
  rw [Local.intrinsic, hm, curvature, h.spatial.toSmoothMetric.four_inChart hχ hp]
  rfl

theorem intrinsic_traces_in_chart (b : Frame h.spatial p)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (hx : χ p ∈ s.U)
    (hm : s.h = coefficients χ (inducedField I J j g)) :
    let e := b.val.map (differential hχ hp).toLinearEquiv
    Local.ricciBlock s (χ p) e = ricci h.spatial b ∧
      Chart.scalarCurvature s.h (χ p) = h.spatial.scalar p := by
  intro e
  have he := h.frame_in_chart b hχ hp hm
  have hR : Local.ricciBlock s (χ p) e = ricci h.spatial b := by
    rw [(traces h.spatial b).1, ← h.intrinsic_in_chart b hχ hp hm]
    ext a c
    exact s.tangent_ricci_sum hx e he (e a) (e c)
  refine ⟨hR, ?_⟩
  rw [s.tangent_scalar_sum hx e he, (traces h.spatial b).2, ← hR]
  rfl

/-- All manifold data except the ambient trace and curvature comparison
are transported from the actual intrinsic fields by the preferred chart. -/
theorem local_components (b : Frame h.spatial p) (s : Slice E (E × ℝ))
    (hx : chartAt E p p ∈ s.U) (hε : s.ε = -1)
    (hm : s.h = coefficients (chartAt E p) (inducedField I J j g))
    (hb : s.b =ᶠ[𝓝 (chartAt E p p)] coefficients (chartAt E p) h.k)
    (hR : Local.ambient s (chartAt E p p)
      (b.val.map (Tensor.modelDirection E p).toLinearEquiv) = h.ambientArray b)
    (hvac : ∀ u v, Chart.ricci s.g (s.L (chartAt E p p)) u v = 0) :
    ComponentEquations (h.ambientArray b) (curvature h.spatial b) (ricci h.spatial b)
      (h.kBlock b) (h.dkArray b) (h.spatial.scalar p) ∧ (h.kBlock b).IsSymm := by
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp := mem_chart_source E p
  let e := b.val.map (Tensor.modelDirection E p).toLinearEquiv
  have he : ∀ a c, s.h (chartAt E p p) (e a) (e c) = if a = c then 1 else 0 :=
    h.frame_in_chart b hχ hp hm
  have hmax := h.mean_eventually_zero hχ ((chartAt E p).map_source hp) hx hm hb
  have hc := Local.components s (chartAt E p p) e hx hε he hmax hvac
  have hk : Local.second s (chartAt E p p) e = h.kBlock b :=
    h.k_in_chart b hχ hp hb.eq_of_nhds
  have hd : h.dkArray b = Local.derivative s (chartAt E p p) e :=
    Local.derivative_ofFormField b.val h.spatial.toSmoothMetric hx hm hb
  have hi : Local.intrinsic s (chartAt E p p) e = curvature h.spatial b :=
    h.intrinsic_in_chart b hχ hp hm
  obtain ⟨hr, hsc⟩ := h.intrinsic_traces_in_chart b hχ hp hx hm
  change Local.ricciBlock s (chartAt E p p) e = _ at hr
  change Local.ambient s (chartAt E p p) e = _ at hR
  rw [hR, hi, hr, hk, ← hd, hsc] at hc
  refine ⟨hc, ?_⟩
  rw [← hk]
  exact Matrix.IsSymm.ext fun i l ↦ s.b_symm hx (e l) (e i)

end Curvature.DivCurl.MaximalVacuum
