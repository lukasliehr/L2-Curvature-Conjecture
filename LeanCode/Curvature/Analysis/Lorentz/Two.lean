import Curvature.Analysis.Lorentz.Two.Dyadic
import Curvature.Analysis.Lorentz.Two.Fatou
import Curvature.Analysis.Lorentz.Two.Product

/-!
# Products and interpolation for the second Lorentz index

Part 3, Lemma 11.24 (st:cz-a:lorentz-two). The modulus version
works for unequal array sizes. The interpolation uses one half
of the logarithmic density in each factor.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Lorentz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {E F : Type*} [NNNorm E] [NNNorm F] {f : X → E} {g : X → F}
    {p q r : ℝ}

theorem two_product (μ : Measure X) (f : X → E) (g : X → F) (he : 1/r = 1/p + 1/q) :
    one μ (fun x => ‖f x‖₊ * ‖g x‖₊) r ≤
      (2:ℝ≥0∞) ^ (1/r) * (two μ f p * two μ g q) :=
  two_product_bound he (.of_forall fun _ => le_rfl)

theorem two_product_scalar {𝕜 : Type*} [NormedField 𝕜] (μ : Measure X)
    (u v : X → 𝕜) (he : 1/r = 1/p + 1/q) :
    one μ (u*v) r ≤ (2:ℝ≥0∞) ^ (1/r) * (two μ u p * two μ v q) :=
  two_product_bound he (.of_forall fun _ => by rw [Pi.mul_apply,enorm_mul])

theorem two_product_finite (he : 1/r = 1/p + 1/q) (hr : 0 < r)
    (hf : two μ f p < ∞) (hg : two μ g q < ∞) :
    one μ (fun x => ‖f x‖₊ * ‖g x‖₊) r < ∞ :=
  (two_product μ f g he).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)) (ENNReal.mul_lt_top hf hg))

theorem two_product_six_two (μ : Measure X) [SFinite μ] (f : X → E)
    (hg : Measurable (fun x => ‖g x‖ₑ)) :
    one μ (fun x => ‖f x‖₊ * ‖g x‖₊) (3/2) ≤
      (2:ℝ≥0∞) ^ (2/3:ℝ) * (two μ f 6 * eLpNorm g 2 μ) := by
  rw [← two_two μ hg,show (2/3:ℝ) = 1/(3/2) by norm_num]
  exact two_product μ f g (by norm_num)

theorem two_product_three (μ : Measure X) (f : X → E) (g : X → F) :
    one μ (fun x => ‖f x‖₊ * ‖g x‖₊) (3/2) ≤
      (2:ℝ≥0∞) ^ (2/3:ℝ) * (two μ f 3 * two μ g 3) := by
  rw [show (2/3:ℝ) = 1/(3/2) by norm_num]
  exact two_product μ f g (by norm_num)

theorem two_three_sq (μ : Measure X) [SFinite μ] (hf : Measurable (fun x => ‖f x‖ₑ)) :
    two μ f 3 ^ 2 ≤ eLpNorm f 2 μ * two μ f 6 := by
  rw [← two_two μ hf,two_square_eq]
  refine Eq.trans_le ?_ (halfWeight_pair μ f f 2 6)
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  dsimp only
  rw [halfWeight,halfWeight,mul_mul_mul_comm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),← Real.rpow_add ht,
    show (1/2-1/2:ℝ)+(1/6-1/2) = 2/3-1 by norm_num,sq]

theorem two_interpolation (μ : Measure X) [SFinite μ]
    (hf : Measurable (fun x => ‖f x‖ₑ)) (h : eLpNorm f 2 μ + two μ f 6 < ∞) :
    two μ f 3 ≤ (eLpNorm f 2 μ * two μ f 6) ^ (1/2:ℝ) ∧
    (eLpNorm f 2 μ * two μ f 6) ^ (1/2:ℝ) ≤ (eLpNorm f 2 μ + two μ f 6) / 2 := by
  constructor
  · have H := ENNReal.rpow_le_rpow (two_three_sq μ hf) (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← ENNReal.rpow_two,one_div,ENNReal.rpow_rpow_inv two_ne_zero] at H
    rwa [one_div]
  · obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.mp h
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
      ← ENNReal.toReal_rpow,ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_ofNat,
      ENNReal.toReal_add h₁.ne h₂.ne,← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg ((eLpNorm f 2 μ).toReal-(two μ f 6).toReal)]⟩

end Curvature.Lorentz
