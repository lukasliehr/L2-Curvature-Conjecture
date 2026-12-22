import Curvature.Optical.ClosedData.Eikonal

/-!
# The screen in ambient coordinates on the closed slab

For `st:x3-098:closed-optical-data`, the negative sign of TU and the
eikonal identity identify the screen with the kernel of the two label
differentials at every included point. The ambient tangent directions
are unrestricted, including on the two caps.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) {χ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "S" => 𝓘(ℝ,E)

def flatIn (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain) (hx : p.2 ∈ χ.source) :
    (ℝ × E) ≃ₗ[ℝ] Dual ℝ (ℝ × E) :=
  (d.metricIn χ (coords χ p)).toBilinForm.toDual
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B :=
      (d.metricIn χ (coords χ p)).toBilinForm) (finBasis ℝ (ℝ × E))).mpr
      (Chart.gram_det_ne_zero (d.metricIn_invertible hχ hp.1 hx) _))

theorem flatIn_apply (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (v w : ℝ × E) :
    d.flatIn hχ hp hx v w = d.metricIn χ (coords χ p) v w := rfl

def screenIn (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) : Screen (ℝ × E) :=
  ⟨d.flatIn hχ hp hx,d.TIn χ (coords χ p),(0,d.VIn χ (coords χ p))⟩

theorem TIn_pair (hx : p.2 ∈ χ.source) (hp : p ∈ cylinder a c M) (v : ℝ × E) :
    d.metricIn χ (coords χ p) (d.TIn χ (coords χ p)) v = -d.ambient.n p * v.1 := by
  rw [d.metricIn_apply,TIn,d.lapseIn_eq hx]
  simp only [map_zero,zero_apply,add_zero]
  have hn := d.positive p.1 hp.1 p.2
  field_simp

theorem VIn_pair (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (v : ℝ × E) :
    d.metricIn χ (coords χ p) (0,d.VIn χ (coords χ p)) v =
      d.b p * d.dUIn χ (coords χ p) (0,v.2) := by
  have hi := ((d.riemannian p.1 hp.1.1).toSmoothMetric.chart_metric hχ).invertible _ (χ.map_source hx)
  change (d.ambient.spatialIn χ (coords χ p)).IsInvertible at hi
  rw [d.metricIn_apply,VIn,d.bIn_eq hχ hp hx,gradientIn]
  simp only [mul_zero,zero_mul,zero_add,map_smul,smul_apply,smul_eq_mul,hi.self_apply_inverse]
  rfl

theorem screenIn_valid (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) : (d.screenIn hχ hp hx).Valid := by
  let z := coords χ p
  have hn : 0 < d.ambient.n p := d.positive p.1 hp.1.1 p.2
  refine ⟨d.metricIn_symm hχ hp.1 hx,?_,?_,?_,?_⟩
  · change d.metricIn χ z (d.TIn χ z) (d.TIn χ z) = _
    rw [d.TIn_pair hx hp.1,TIn,d.lapseIn_eq hx]
    rw [neg_mul,mul_inv_cancel₀ hn.ne']
  · change d.metricIn χ z (0,d.VIn χ z) (0,d.VIn χ z) = _
    rw [d.metricIn_apply]
    simpa only [mul_zero,zero_add] using d.VIn_unit hχ hp hx
  · change d.metricIn χ z (d.TIn χ z) (0,d.VIn χ z) = _
    rw [d.TIn_pair hx hp.1,mul_zero]
  · intro x hx'
    have h₀ : d.metricIn χ z (d.TIn χ z) x.val = 0 := x.property.1
    rw [d.TIn_pair hx hp.1] at h₀
    have ht := (mul_eq_zero.mp h₀).resolve_left (neg_ne_zero.mpr hn.ne')
    have hne : x.val.2 ≠ 0 := fun h => hx' (Subtype.ext (Prod.ext ht h))
    change 0 < d.metricIn χ z x.val x.val
    rw [d.metricIn_apply,ht,mul_zero,zero_add]
    exact d.spatialIn_positive hχ hp.1 hx _ hne

theorem screenIn_rank (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) : finrank ℝ (d.screenIn hχ hp hx).plane = 2 := by
  rw [(d.screenIn_valid hχ hp hx).finrank_plane,d.interior.dimension_four]

theorem screenIn_iff (hχ : χ ∈ maximalAtlas S ∞ M) (hp : p ∈ d.domain)
    (hx : p.2 ∈ χ.source) (v : ℝ × E) :
    v ∈ (d.screenIn hχ hp hx).plane ↔ v.1 = 0 ∧ d.dUIn χ (coords χ p) v = 0 := by
  rw [Screen.mem,screenIn]
  simp only [flatIn_apply,d.TIn_pair hx hp.1,d.VIn_pair hχ hp hx,mul_eq_zero,
    neg_eq_zero,show d.ambient.n p ≠ 0 from (d.positive p.1 hp.1.1 p.2).ne',
    (d.b_pos hp).ne',false_or]
  exact and_congr_right fun h => by rw [show ((0:ℝ),v.2) = v from Prod.ext h.symm rfl]

end Curvature.Optical.ClosedData
