import Curvature.LowReference.CoreData.Core
import Curvature.LowReference.CoreData.PrefixBands
import Curvature.ProductSlab.WaveTransfer.Representation

/-!
# The constants and the sizes of the endpoint estimate

For Lemma `st:fd180-2:uniform`. The constants `C̄_I`, `C_R = C₀√2K_R`, `J` and `C_wave` depend only
on the low choices and `K_R`, so they are fixed before M. For `0 < ε ≤ δ/M⁴` with `δ ≤ 1 ≤ M` the
size `m = Mε` is at most δ, and all powers of M which occur in the endpoint estimate are absorbed.
-/

noncomputable section

namespace Curvature.NormalRecord

open Initial.Annulus (Parameters)
open LowReference.CapBands (bandCost)
open ProductSlab (cauchyConstant uniformBand uniformWave)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace PrefixChoices

variable (Q : PrefixChoices p)

/-- The bound `C̄_I = max(1,C_sel/(2π)^{3/2})` of the constant `C_I'` of the core data. -/
def capBound : ℝ := max 1 (Q.low.choices.inverse.C / (2 * Real.pi) ^ (3/2:ℝ))

/-- The constant `C_R = C₀√2K_R`. It is the ratio of `α = √2K_Rη` to `m = η/C₀`. -/
def residualCost (K_R : ℝ) : ℝ := Q.C₀ * √2 * K_R

/-- The constant `J = max(1,C_U²C̄_I,2√2C_UC̄_I(1+C_S))` with `C_U = 3·10⁶K_W²` and `C_S = K_W`. -/
def testCost : ℝ := max 1 (max (cauchyConstant Q.wave.K ^ 2 * Q.capBound)
  (2 * √2 * cauchyConstant Q.wave.K * Q.capBound * (1 + Q.wave.K)))

/-- The atom constant `K_band` of the short datum. -/
def atomBound : ℝ := uniformBand Q.wave.K (bandCost Q)

/-- The constant `C_wave` of the representation lemma at `C̄_I`, `C_S = K_W` and the band bound. -/
def waveBound : ℝ := uniformWave Q.wave.K Q.capBound Q.wave.K (bandCost Q)

theorem one_le_capBound : 1 ≤ Q.capBound := le_max_left _ _

theorem one_le_testCost : 1 ≤ Q.testCost := le_max_left _ _

theorem one_le_atomBound : 1 ≤ Q.atomBound := le_max_left _ _

theorem one_le_waveBound : 1 ≤ Q.waveBound := le_max_left _ _

theorem one_le_C₀ : 1 ≤ Q.C₀ :=
  (by norm_num : (1:ℝ) ≤ 16).trans ((le_max_left _ _).trans Q.lower)

theorem one_le_residualCost {K_R : ℝ} (h : 1 ≤ K_R) : 1 ≤ Q.residualCost K_R :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le Q.one_le_C₀
    (Real.one_le_sqrt.mpr one_le_two)) h

end PrefixChoices

/-- The consequences of `0 < ε ≤ δ/M⁴` with `δ ≤ 1 ≤ M` for the size `m = Mε`. -/
structure SmallSizes (δ M ε : ℝ) : Prop where
  one_le : 1 ≤ M
  pos : 0 < ε
  /-- `m ≤ δ` -/
  size : M * ε ≤ δ
  /-- `M³ε ≤ 1` -/
  cube : M ^ 3 * ε ≤ 1
  /-- `M²√ε ≤ 1` -/
  root : M ^ 2 * √ε ≤ 1
  /-- `Mm² ≤ ε` -/
  quadratic : M * (M * ε) ^ 2 ≤ ε
  /-- `m^{3/2} ≤ ε` -/
  half : (M * ε) ^ (3/2:ℝ) ≤ ε
  /-- `√ε m ≤ ε` -/
  mixed : √ε * (M * ε) ≤ ε

theorem small_sizes {δ M ε : ℝ} (h₁ : δ ≤ 1) (hM : 1 ≤ M) (hε : 0 < ε) (h : ε ≤ δ / M ^ 4) :
    SmallSizes δ M ε := by
  have h₀ : 0 < M := zero_lt_one.trans_le hM
  have h₄ : M ^ 4 * ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos h₀ 4)).mp h
  have hs : 0 ≤ √ε := Real.sqrt_nonneg ε
  have hq : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hc : M ^ 3 * ε ≤ 1 :=
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h₄).trans h₁
  have hr : M ^ 2 * √ε ≤ 1 := by
    refine (sq_le_one_iff₀ (mul_nonneg (sq_nonneg M) hs)).mp ?_
    calc (M ^ 2 * √ε) ^ 2 = M ^ 4 * √ε ^ 2 := by ring
      _ ≤ 1 := by rw [hq]; exact h₄.trans h₁
  refine ⟨hM,hε,?_,hc,hr,?_,?_,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hε.le) h₄
    exact le_self_pow₀ hM (by norm_num)
  · calc M * (M * ε) ^ 2 = M ^ 3 * ε * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hc hε.le
      _ = ε := one_mul ε
  · have hm : 0 < M * ε := mul_pos h₀ hε
    have h₂ : M * √(M * ε) ≤ 1 := by
      refine (sq_le_one_iff₀ (mul_nonneg h₀.le (Real.sqrt_nonneg _))).mp ?_
      calc (M * √(M * ε)) ^ 2 = M ^ 2 * √(M * ε) ^ 2 := by ring
        _ = M ^ 3 * ε := by rw [Real.sq_sqrt hm.le]; ring
        _ ≤ 1 := hc
    calc (M * ε) ^ (3/2:ℝ) = M * ε * √(M * ε) := by
          rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hm,Real.rpow_one,Real.sqrt_eq_rpow]
      _ = M * √(M * ε) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h₂ hε.le
      _ = ε := one_mul ε
  · have h₂ : M * √ε ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hM two_ne_zero) hs).trans hr
    calc √ε * (M * ε) = M * √ε * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h₂ hε.le
      _ = ε := one_mul ε

end Curvature.NormalRecord
