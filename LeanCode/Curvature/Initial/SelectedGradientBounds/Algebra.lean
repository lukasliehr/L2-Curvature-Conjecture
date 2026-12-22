import Curvature.Parabolic.GraphCoefficients.Bilinear

/-!
# Perturbation of the three quotient jets

The linear part of each quotient jet is a unit Euclidean vector. The
second lapse variation is kept separate, with no pointwise smallness
assumed for it.
-/

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedGradientBounds
open Parabolic.Graph (Ambient form_sub form_one form_bound)
open RicciCoordinates (Mat form)

set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

variable {a v ε C : ℝ} {Y E : Ambient}

theorem inverse (ha : |a - 1| ≤ C * ε) (hl : 1/2 ≤ a) :
    |a⁻¹| ≤ 2 ∧ |a⁻¹ - 1| ≤ 2 * C * ε := by
  have hp : 0 < a := by linarith
  have hi : |a⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hp),inv_le_iff_one_le_mul₀ hp]
    linarith
  refine ⟨hi,?_⟩
  rw [show a⁻¹ - 1 = a⁻¹ * (1-a) by rw [mul_sub,mul_one,inv_mul_cancel₀ hp.ne'],
    abs_mul,abs_sub_comm,mul_assoc]
  exact mul_le_mul hi ha (abs_nonneg _) (by norm_num)

theorem unit_error (hE : ‖E‖ = 1) (hY : ‖Y - E‖ ≤ C * ε)
    (hi : |a⁻¹| ≤ 2) (he : |a⁻¹ - 1| ≤ 2 * C * ε) :
    ‖a⁻¹ • Y - E‖ ≤ 4 * C * ε := by
  rw [show a⁻¹ • Y - E = a⁻¹ • (Y-E) + (a⁻¹-1) • E by module]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hE,mul_one]
  exact (add_le_add (mul_le_mul hi hY (norm_nonneg _) (by norm_num)) he).trans_eq (by ring)

theorem size (hC : 1 ≤ C) (hε : ε ≤ 1) (hE : ‖E‖ = 1) (hY : ‖Y - E‖ ≤ C * ε) :
    ‖Y‖ ≤ 2 * C := by
  have hh := norm_le_norm_sub_add Y E
  rw [hE] at hh
  linarith only [hh,hY,hC,mul_le_of_le_one_right (zero_le_one.trans hC) hε]

def cost (C : ℝ) := 4*C + 8*C^2 + 16*C^2 + 32*C^3 + 8*C

theorem cost_one (hC : 1 ≤ C) : 1 ≤ cost C := by
  have hc := zero_le_one.trans hC
  unfold cost
  linarith only [hC,sq_nonneg C,pow_nonneg hc 3]

theorem quotient (hC : 1 ≤ C) (hε : 0 ≤ ε) (hu : ε ≤ 1)
    (hi : |a⁻¹| ≤ 2) (he : |a⁻¹ - 1| ≤ 2 * C * ε)
    (hv : |v| ≤ C * ε) {N W Z w e : Ambient} (hw : ‖w‖ = 1) (hd : ‖e‖ = 1)
    (hN : ‖N - w‖ ≤ C * ε) (hW : ‖W - e‖ ≤ C * ε) (hZ : ‖Z - -w‖ ≤ C * ε)
    (b : ℝ) :
    ‖a⁻¹ • N - w‖ ≤ cost C * ε ∧
    ‖a⁻¹ • W - (a⁻¹^2 * v) • N - e‖ ≤ cost C * ε ∧
    ‖a⁻¹ • Z - (2 * a⁻¹^2 * v) • W + (2 * a⁻¹^3 * v^2 - a⁻¹^2 * b) • N - -w‖ ≤
      cost C * (ε + |b|) := by
  have hc := zero_le_one.trans hC
  have hn := size hC hu hw hN
  have hW' := size hC hu hd hW
  have hzero := unit_error hw hN hi he
  have hone := unit_error hd hW hi he
  have htwo := unit_error ((norm_neg w).trans hw) hZ hi he
  have hbase : 4*C + 8*C^2 ≤ cost C := by
    unfold cost
    linarith only [sq_nonneg C,hc,pow_nonneg hc 3]
  refine ⟨hzero.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (by positivity)).trans hbase) hε),?_,?_⟩
  · rw [sub_right_comm]
    refine (norm_sub_le ..).trans ((add_le_add hone (show ‖(a⁻¹^2 * v) • N‖ ≤ 2^2 * (C * ε) * (2*C) from ?_)).trans
      ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hbase hε)))
    · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_pow]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hi 2) hv (abs_nonneg _)
        (by norm_num)) hn (norm_nonneg _) (by positivity)
    · ring
  · have hsq : |v|^2 ≤ C^2 * ε := (pow_le_pow_left₀ (abs_nonneg _) hv 2).trans (by
      rw [mul_pow,sq ε]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε hu) (sq_nonneg _))
    have ht : ‖(2 * a⁻¹^2 * v) • W‖ ≤ 2 * 2^2 * (C * ε) * (2*C) := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
    have hh : ‖(2 * a⁻¹^3 * v^2 - a⁻¹^2 * b) • N‖ ≤
        (2 * 2^3 * (C^2 * ε) + 2^2 * |b|) * (2*C) := by
      rw [norm_smul,Real.norm_eq_abs]
      refine mul_le_mul ((abs_sub ..).trans ?_) hn (norm_nonneg _) (by positivity)
      rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
    rw [add_sub_right_comm,sub_right_comm]
    refine (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add htwo ht)) hh).trans ?_)
    unfold cost
    linarith only [mul_nonneg (sq_nonneg C) hε,mul_nonneg hc hε,
      mul_nonneg hc (abs_nonneg b),mul_nonneg (sq_nonneg C) (abs_nonneg b),
      mul_nonneg (pow_nonneg hc 3) (abs_nonneg b)]

/-- Comparison with the Euclidean covector, valid also when the controlled
error is larger than the metric perturbation scale. -/
theorem metric_error {G : Mat 3} {Cp δ : ℝ} (hC : 0 ≤ C) (hCp : 0 ≤ Cp)
    (hε : 0 ≤ ε) (hu : ε ≤ 1) (hm : ‖G - 1‖ ≤ 3 * Cp * ε)
    (hδ : ε ≤ δ) (hE : ‖E‖ = 1) (hY : ‖Y-E‖ ≤ C * δ) :
    ‖form G Y - innerSL ℝ E‖ ≤ (C + 3 * Cp * (C + 1)) * δ := by
  have hd := hε.trans hδ
  have hy : ‖Y‖ ≤ C * δ + 1 := (norm_le_norm_sub_add Y E).trans (add_le_add hY hE.le)
  have ht : ε * ‖Y‖ ≤ (C+1)*δ := calc
    _ ≤ ε * (C * δ + 1) := mul_le_mul_of_nonneg_left hy hε
    _ = ε * (C * δ) + ε := by ring
    _ ≤ C * δ + δ := add_le_add (mul_le_of_le_one_left (by positivity) hu) hδ
    _ = _ := by ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖form G Y z - ⟪E,z⟫‖ ≤ _
  rw [Real.norm_eq_abs,show form G Y z - ⟪E,z⟫ = ⟪Y-E,z⟫ + form (G-1) Y z by
    rw [inner_sub_left,form_sub,form_one]; ring]
  refine (abs_add_le ..).trans ?_
  have h₁ := (abs_real_inner_le_norm (Y-E) z).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  have h₂ := (form_bound (G-1) Y z).trans
    (mul_le_mul_of_nonneg_right ((opNorm_le_frobenius _).trans hm) (by positivity))
  refine (add_le_add h₁ h₂).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 3*Cp by positivity)) (norm_nonneg z)]

end Curvature.Initial.SelectedGradientBounds
