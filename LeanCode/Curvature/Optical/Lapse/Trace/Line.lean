import Curvature.Optical.Lapse.Interval
import Curvature.Sequence.Holder.Powers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A pointwise bound on a complete transverse line

Lemma 75.9 (`st:first-optical:connection-lapse:trace`).
Finiteness of one positive power integral forces every value of
another power to be bounded by the total variation. Otherwise the
first integrand has a strictly positive lower bound on a half-line.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Optical.Lapse

private theorem abs_increment {g d : ℝ → ℝ} (hd : Continuous d)
    (he : ∀ t, HasDerivAt g (d t) t) {s t : ℝ} (hst : s ≤ t) :
    ENNReal.ofReal (g s - g t) ≤ ∫⁻ r, ‖d r‖ₑ := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  obtain ⟨hi,h⟩ := interval_ftc (hc.continuousOn (s := Icc s t)) hd.continuousOn
    (fun x _ => he x) le_rfl hst le_rfl
  calc
    _ ≤ ENNReal.ofReal ‖g t - g s‖ := ENNReal.ofReal_le_ofReal (by
      rw [Real.norm_eq_abs,abs_sub_comm]; exact le_abs_self _)
    _ ≤ ∫⁻ r in Icc s t, ‖d r‖ₑ := by
      rw [h,← ofReal_integral_norm_eq_lintegral_enorm hi]
      exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

theorem line_bound {q m : ℝ} (hq : 0 < q) (hm : 0 < m)
    {f d : ℝ → ℝ} (hf : ∀ s, 0 ≤ f s)
    (hi : (∫⁻ t, ‖f t‖ₑ ^ q) < ⊤)
    (hd : Continuous d) (he : ∀ t, HasDerivAt (fun r => f r ^ m) (d t) t)
    (s : ℝ) : ‖f s‖ₑ ^ m ≤ ∫⁻ t, ‖d t‖ₑ := by
  rw [Real.enorm_of_nonneg (hf s),ENNReal.ofReal_rpow_of_nonneg (hf s) hm.le]
  by_contra! h
  let B := ∫⁻ t, ‖d t‖ₑ
  have hb : B < ⊤ := h.trans ENNReal.ofReal_lt_top
  have hl : B.toReal < f s ^ m :=
    (ENNReal.lt_ofReal_iff_toReal_lt hb.ne).mp h
  let δ := (f s ^ m - B.toReal) ^ m⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (sub_pos.mpr hl) _
  have low (t : ℝ) (ht : s ≤ t) : δ ≤ f t := by
    have H := (ENNReal.ofReal_le_iff_le_toReal hb.ne).mp (abs_increment hd he ht)
    exact (Real.rpow_inv_le_iff_of_pos (sub_nonneg.mpr hl.le) (hf t) hm).mpr
      (by linarith)
  have hc : (∫⁻ _ in Ici s, ENNReal.ofReal δ ^ q) = ⊤ := by
    rw [setLIntegral_const,Real.volume_Ici,ENNReal.mul_top]
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_ne_top).ne'
  apply hi.not_ge
  rw [← hc]
  refine (setLIntegral_mono' measurableSet_Ici (f := fun _ => ENNReal.ofReal δ ^ q)
    (g := fun t => ‖f t‖ₑ ^ q) ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  intro t ht
  rw [Real.enorm_of_nonneg (hf t)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (low t ht)) hq.le

def powerRate (m F d : ℝ) : ℝ := d * (m/2) * (F^2)^(m/2-1)

theorem power_rate {m : ℝ} (hm : 2 ≤ m) {f : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ f s) {d s : ℝ} (hd : HasDerivAt (fun t => f t ^ 2) d s) :
    HasDerivAt (fun t => f t ^ m) (powerRate m (f s) d) s := by
  have he : (fun t => (f t ^ 2) ^ (m/2)) = (fun t => f t ^ m) := by
    funext t
    rw [← Real.rpow_two,← Real.rpow_mul (hf t),show (2:ℝ)*(m/2) = m by ring]
  exact he ▸ hd.rpow_const (Or.inr (by linarith : 1 ≤ m/2))

theorem rate_bound {m F D L d : ℝ} (hm : 2 ≤ m) (hF : 0 ≤ F)
    (h : |d| ≤ 2 * L * F * D) :
    |powerRate m F d| ≤ m * L * (F^(m-1) * D) := by
  have hm' : 0 ≤ m/2 := by linarith
  have hp : 0 ≤ (F^2)^(m/2-1) := by positivity
  rw [powerRate,abs_mul,abs_mul,abs_of_nonneg hm',abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hm') hp).trans_eq ?_
  have he : F^(m-1) = F * (F^2)^(m/2-1) := by
    rw [← Real.rpow_two,← Real.rpow_mul hF]
    nth_rw 2 [← Real.rpow_one F]
    rw [← Real.rpow_add_of_nonneg hF (by norm_num) (by linarith)]
    ring_nf
  rw [he]
  ring

end Curvature.Optical.Lapse
