import Curvature.DivCurl.Recovery.Current.Bounds
import Curvature.DivCurl.CompactParts
import Curvature.Analysis.ExtendedNorm

/-!
# Integrating the tested current inequality

Step 3 of `st:a21-intrinsic-recovery:bounds`. The two products use
Cauchy–Schwarz with the same cutoff on the derivative as in the
left side. The fourth norm arises from the square of the weighted
field, without any global fourth-norm assumption.
-/

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Curvature.DivCurl.Recovery.Current

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

private theorem l2_real {f : A → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [toReal_eLpNorm hf.1,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1]
  simp [Real.sqrt_eq_rpow]

private theorem sq_integral {f : A → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [l2_real hf,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

private theorem product_integral {f g : A → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) μ ∧
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  rw [l2_real hf,l2_real hg]
  simpa only [Real.norm_eq_abs,sq_abs] using Parabolic.integral_cauchy_schwarz hf hg

/-- Here `G` is the weighted derivative length, `u` the weighted field
length, `D` the tested divergence and `J` the signed derivative term
from integration by parts. -/
theorem estimate_of_parts (n : ℕ) {f G r d u D J : A → ℝ}
    (hf : MemLp f 2 μ) (hG : MemLp G 2 μ) (hr : MemLp r 2 μ) (hd : MemLp d 2 μ)
    (hu : MemLp (fun x => u x ^ 2) 2 μ)
    (hiD : Integrable D μ) (hiJ : Integrable J μ)
    (hparts : (∫ x, D x ∂μ) = -2 * ∫ x, J x ∂μ)
    (hdiv : ∀ x, G x ^ 2 ≤ D x + traceCost n * d x ^ 2 +
      errorCost n * (‖r x‖ * ‖u x ^ 2‖))
    (hj : ∀ x, -J x ≤ vectorCost n * (‖f x‖ * ‖G x‖)) :
    (eLpNorm G 2 μ).toReal ^ 2 ≤
      traceCost n * (eLpNorm d 2 μ).toReal ^ 2 +
      errorCost n * (eLpNorm r 2 μ).toReal * (eLpNorm u 4 μ).toReal ^ 2 +
      2 * vectorCost n * (eLpNorm f 2 μ).toReal * (eLpNorm G 2 μ).toReal := by
  obtain ⟨hir,hur⟩ := product_integral hr hu
  obtain ⟨hif,hfg⟩ := product_integral hf hG
  rw [Sequence.extended_norm_square, show (2:ℝ≥0∞) * 2 = 4 by norm_num,
    ENNReal.toReal_pow] at hur
  have he := integral_mono hiJ.neg (hif.const_mul (vectorCost n)) hj
  simp only [Pi.neg_apply,integral_neg,integral_const_mul] at he
  have hd' := hd.integrable_sq.const_mul (traceCost n)
  have hr' := hir.const_mul (errorCost n)
  have h := integral_mono hG.integrable_sq ((hiD.add hd').add hr') hdiv
  rw [integral_add' (hiD.add hd') hr',integral_add' hiD hd',
    integral_const_mul, integral_const_mul,sq_integral hG,sq_integral hd,hparts] at h
  linarith only [h,he,mul_le_mul_of_nonneg_left hur (errorCost_nonneg n),
    mul_le_mul_of_nonneg_left hfg (vectorCost_nonneg n)]

def cutoffCost (n : ℕ) (L : ℝ) : ℝ :=
  traceCost n * L^2 + errorCost n * L + 2 * vectorCost n * L

theorem cutoffCost_nonneg (n : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ cutoffCost n L := by
  have := traceCost_nonneg n
  have := errorCost_nonneg n
  have := vectorCost_nonneg n
  unfold cutoffCost
  positivity

theorem cost_bound (n : ℕ) {L X u D R F : ℝ} (hL : 0 ≤ L) (hx : 0 ≤ X) (hd : 0 ≤ D)
    (hD : D ≤ L) (hR : R ≤ L) (hF : F ≤ L)
    (h : X^2 ≤ traceCost n * D^2 + errorCost n * R * u^2 + 2 * vectorCost n * F * X) :
    X^2 ≤ cutoffCost n L * (1 + u^2 + X) := by
  have ht := traceCost_nonneg n
  have he := errorCost_nonneg n
  have hv := vectorCost_nonneg n
  have hc : traceCost n * L^2 ≤ cutoffCost n L :=
    (le_add_of_nonneg_right (show 0 ≤ errorCost n * L by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hr : errorCost n * L ≤ cutoffCost n L :=
    (le_add_of_nonneg_left (show 0 ≤ traceCost n * L^2 by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hf : 2 * vectorCost n * L ≤ cutoffCost n L :=
    le_add_of_nonneg_left (by positivity)
  rw [mul_add,mul_add,mul_one]
  exact h.trans (add_le_add (add_le_add
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hD 2) ht).trans hc)
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hR he).trans hr) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hF (by positivity)).trans hf) hx))

end Curvature.DivCurl.Recovery.Current
