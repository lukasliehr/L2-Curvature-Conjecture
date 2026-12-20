import Curvature.Angular.Arc.Circle
import Curvature.Angular.CrossMap.Jacobian
import Curvature.Angular.Mask.Admissible

/-!
# Chord control implies area distortion control

Pass to the limit along a great circle in an arbitrary unit tangent
direction. This uses the given chord constant, which need not be the
particular constant produced by the differential estimates.
-/

open Filter Metric Module
open scoped Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Curvature.Angular

variable {M : Sphere → Sphere} {K : ℝ}

private theorem speed_bounds {a b : ℝ → Space} (ha : DifferentiableAt ℝ a 0)
    (hb : DifferentiableAt ℝ b 0)
    (hd : ∀ t, K⁻¹ * ‖a t - a 0‖ ≤ ‖b t - b 0‖ ∧ ‖b t - b 0‖ ≤ K * ‖a t - a 0‖) :
    K⁻¹ * ‖deriv a 0‖ ≤ ‖deriv b 0‖ ∧ ‖deriv b 0‖ ≤ K * ‖deriv a 0‖ := by
  have h := ha.hasDerivAt.tendsto_slope_zero.norm
  have g := hb.hasDerivAt.tendsto_slope_zero.norm
  constructor
  · refine le_of_tendsto_of_tendsto' (h.const_mul _) g fun t => ?_
    rw [zero_add, norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hd t).1 (norm_nonneg _)
  · refine le_of_tendsto_of_tendsto' g (h.const_mul _) fun t => ?_
    rw [zero_add, norm_smul, norm_smul, mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hd t).2 (norm_nonneg _)

private theorem roundDifferential_curve_bounds (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M)
    (hd : ∀ z w, K⁻¹ * dist z w ≤ dist (M z) (M w) ∧ dist (M z) (M w) ≤ K * dist z w)
    {c : ℝ → Sphere} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c) :
    let v := identifyPlane (c 0) (sphereVelocity c 0)
    K⁻¹ * ‖v‖ ≤ ‖roundDifferential M (c 0) v‖ ∧
      ‖roundDifferential M (c 0) v‖ ≤ K * ‖v‖ := by
  have h₁ : ContDiff ℝ 1 (fun t => (c t : Space)) := (contMDiff_coe_sphere.comp hc).contDiff
  have h₂ : ContDiff ℝ 1 (fun t => (M (c t) : Space)) :=
    (contMDiff_coe_sphere.comp (hM.comp hc)).contDiff
  dsimp only
  rw [roundDifferential_apply, Submodule.coe_norm, Submodule.coe_norm,
    identifyPlane_coe, identifyPlane_coe, tangentIncl_velocity hc, ← deriv_sphere_map hc hM]
  apply speed_bounds (h₁.differentiable one_ne_zero _) (h₂.differentiable one_ne_zero _)
  intro t
  simpa only [Subtype.dist_eq, dist_eq_norm] using hd (c t) (c 0)

private theorem roundDifferential_unit_bounds (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M)
    (hd : ∀ z w, K⁻¹ * dist z w ≤ dist (M z) (M w) ∧ dist (M z) (M w) ≤ K * dist z w)
    (z : Sphere) (v : planeAt z) (hv : ‖v‖ = 1) :
    K⁻¹ * ‖v‖ ≤ ‖roundDifferential M z v‖ ∧ ‖roundDifferential M z v‖ ≤ K * ‖v‖ := by
  have ho : ⟪(z : Space), (v : Space)⟫ = 0 := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right, ← planeAt_eq]
    exact v.property
  let c := greatCircle z v hv ho
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 1 c :=
    sphere_curve_contMDiff ((greatCircle_smooth z v hv ho).of_le (by simp))
  have hz : c 0 = z := by ext; simp [c, greatCircle]
  have he : (identifyPlane (c 0) (sphereVelocity c 0) : Space) = (v : Space) := by
    rw [identifyPlane_coe, tangentIncl_velocity hc]
    simp only [c, (greatCircle_hasDerivAt z v hv ho 0).deriv, Real.sin_zero, Real.cos_zero,
      neg_zero, zero_smul, one_smul, zero_add]
  have transfer (y : Sphere) (w : planeAt y) (hy : y = z) (hw : (w : Space) = (v : Space)) :
      (K⁻¹ * ‖w‖ ≤ ‖roundDifferential M y w‖ ∧ ‖roundDifferential M y w‖ ≤ K * ‖w‖) →
      (K⁻¹ * ‖v‖ ≤ ‖roundDifferential M z v‖ ∧ ‖roundDifferential M z v‖ ≤ K * ‖v‖) := by
    subst y
    rw [show w = v from Subtype.ext hw]
    exact id
  exact transfer _ _ hz he (roundDifferential_curve_bounds hM hd hc)

/-- The differential has the same two-sided bounds as the chords. -/
theorem roundDifferential_bounds (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M)
    (hd : ∀ z w, K⁻¹ * dist z w ≤ dist (M z) (M w) ∧ dist (M z) (M w) ≤ K * dist z w)
    (z : Sphere) (v : planeAt z) :
    K⁻¹ * ‖v‖ ≤ ‖roundDifferential M z v‖ ∧ ‖roundDifferential M z v‖ ≤ K * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hp := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    rw [show w = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have hu := roundDifferential_unit_bounds hM hd z w hw
  rw [hw, mul_one, mul_one] at hu
  have hscale : ‖v‖ • w = v := smul_inv_smul₀ hp.ne' _
  have hD : ‖roundDifferential M z v‖ = ‖roundDifferential M z w‖ * ‖v‖ := by
    conv_lhs => rw [← hscale, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_comm]
  rw [hD]
  exact ⟨mul_le_mul_of_nonneg_right hu.1 hp.le, mul_le_mul_of_nonneg_right hu.2 hp.le⟩

/-- Jacobian bounds for *any* admissible two-sided chord constant. -/
theorem roundJacobian_bounds (hM : ContMDiff (𝓡 2) (𝓡 2) 1 M) (hK : 1 ≤ K)
    (hd : ∀ z w, K⁻¹ * dist z w ≤ dist (M z) (M w) ∧ dist (M z) (M w) ≤ K * dist z w)
    (z : Sphere) : (K ^ 2)⁻¹ ≤ roundJacobian M z ∧ roundJacobian M z ≤ K ^ 2 := by
  rw [← inv_pow]
  exact plane_normDet_bounds (roundDifferential M z) (planeAt_finrank z)
    (inv_pos.mpr (zero_lt_one.trans_le hK)) (roundDifferential_bounds hM hd z)

end Curvature.Angular
