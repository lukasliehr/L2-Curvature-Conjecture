import Curvature.Heat.Scale.Operators.Costs
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Rescaling the positive interpolation parameter

Dilation preserves the measure dt/t. The extended inequalities
also apply when the input integral is infinite or the multiplying
constant is zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Interpolation.Pair

variable {𝕜 Z E F W G H : Type*} [RCLike 𝕜]
    [AddCommGroup Z] [Module 𝕜 Z] [AddCommGroup W] [Module 𝕜 W]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {P : Pair 𝕜 Z E F} {Q : Pair 𝕜 W G H}
    {x : Z} {y : W} {a b d r t s : ℝ}

/-- Logarithmic substitution on the whole positive half-line. -/
theorem logarithmic_dilation (hd : 0 < d) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r⁻¹ * f r) =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r⁻¹ * f (d*r) := by
  let g := fun t => d*t
  have he : g '' Ioi 0 = Ioi 0 := by
    ext x
    exact ⟨by rintro ⟨t,ht,rfl⟩; exact mul_pos hd ht,
      fun hx => ⟨x/d,div_pos hx hd,mul_div_cancel₀ _ hd.ne'⟩⟩
  have h (t) (_ : t ∈ Ioi (0:ℝ)) : HasDerivWithinAt g d (Ioi 0) t := by
    simpa only [g,mul_one] using ((hasDerivAt_id' t).const_mul d).hasDerivWithinAt
      (s := Ioi (0:ℝ))
  have hm : MonotoneOn g (Ioi 0) := fun _ _ _ _ h' => mul_le_mul_of_nonneg_left h' hd.le
  have hh := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    measurableSet_Ioi (f' := fun _ => d) h hm (fun t => ENNReal.ofReal t⁻¹ * f t)
  rw [he] at hh
  refine hh.trans (lintegral_congr fun t => ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul hd.le]
  simp only [g,mul_inv,← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]

/-- Pull a bound on K through the integral. The exponent is arbitrary
as this inequality concerns the extended costs. -/
theorem size_of_K (P : Pair 𝕜 Z E F) (Q : Pair 𝕜 W G H)
    (hx : x ∈ P.total) (hy : y ∈ Q.total) (ha : 0 ≤ a) (hd : 0 < d)
    (h : ∀ r : ℝ, 0 < r → Q.K r y ≤ a * P.K (d*r) x) (s : ℝ) :
    Q.size s y ≤ ENNReal.ofReal (a * d^s) * P.size s x := by
  have hc : 0 ≤ a*d^s := mul_nonneg ha (Real.rpow_nonneg hd.le _)
  have he (r : ℝ) (hr : 0 < r) :
      Q.weighted s y r ≤ ENNReal.ofReal (a*d^s) * P.weighted s x (d*r) := by
    rw [weighted,weighted,← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hd hr).le _),← ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (h r hr) (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [Real.mul_rpow hd.le hr.le,Real.rpow_neg hd.le]
    have hn := Real.rpow_pos_of_pos hd s
    field_simp
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,mul_pow,Pair.size_sq _ _ hy,Pair.size_sq _ _ hx,
    logarithmic_dilation hd (fun t => P.weighted s x t ^ 2),
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply setLIntegral_mono' measurableSet_Ioi
  intro r hr
  rw [mul_left_comm (ENNReal.ofReal _ ^ 2),← mul_pow]
  exact mul_le_mul_right (pow_le_pow_left₀ zero_le (he r hr) 2) _

theorem Transfers.size_max (h : Transfers P Q a b x y) (hx : x ∈ P.total)
    (ha : 0 ≤ a) (s : ℝ) : Q.size s y ≤ ENNReal.ofReal (max a b) * P.size s x := by
  simpa only [Real.one_rpow,mul_one] using size_of_K P Q hx (h.mem hx)
    (ha.trans (le_max_left a b)) one_pos
    (fun r hr => by rw [one_mul]; exact h.K_max hx ha hr) s

theorem Transfers.size_power (h : Transfers P Q a b x y) (hx : x ∈ P.total)
    (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    Q.size s y ≤ ENNReal.ofReal (a^(1-s)*b^s) * P.size s x := by
  have hd := div_pos hb ha
  have he : a^(1-s)*b^s = a*(b/a)^s := by
    rw [Real.rpow_sub ha,Real.rpow_one,Real.div_rpow hb.le ha.le]
    ring
  rw [he]
  refine size_of_K P Q hx (h.mem hx) ha.le hd (fun r hr => ?_) s
  exact h.K_scale hx ha.le hr (mul_pos hd hr) (by field_simp)

end Curvature.Interpolation.Pair
