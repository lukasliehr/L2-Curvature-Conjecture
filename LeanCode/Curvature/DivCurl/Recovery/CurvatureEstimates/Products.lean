import Curvature.Analysis.ExtendedNorm

/-!
# Products in the differentiated Gauss and commutator bounds

For `st:a21-intrinsic-recovery:bounds`, use norms in the completed
measure. The cubic estimate is the endpoint at order zero, where no
supremum estimate on the second form is available yet.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.DivCurl.Recovery.Estimates

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {p : ℝ≥0∞}
    {f g w : A → ℝ} {a b C D : ℝ}

theorem dominated (hC : 0 ≤ C) (hf : eLpNorm f p μ ≤ ENNReal.ofReal a)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ x, w x ≤ C * f x) :
    eLpNorm w p μ ≤ ENNReal.ofReal (C * a) := by
  rw [ENNReal.ofReal_mul hC]
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) p)
    (mul_le_mul_right hf _)
  rw [Real.norm_of_nonneg (hw x)]
  exact (h x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)

theorem weighted_sum (hp : 1 ≤ p) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (mf : Measurable f) (mg : Measurable g)
    (hf : eLpNorm f p μ ≤ ENNReal.ofReal a) (hg : eLpNorm g p μ ≤ ENNReal.ofReal b)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ x, w x ≤ C * (f x + D * g x)) :
    eLpNorm w p μ ≤ ENNReal.ofReal (C * (a + D * b)) := by
  refine dominated (f := f + D • g) hC ?_ hw h
  rw [ENNReal.ofReal_add ha (mul_nonneg hD hb),ENNReal.ofReal_mul hD]
  refine (eLpNorm_add_le mf.aestronglyMeasurable (mg.aestronglyMeasurable.const_smul D) hp).trans
    (add_le_add hf ?_)
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg hD]
  exact mul_le_mul_right hg _

theorem bounded_mul (ha : 0 ≤ a) (hf : ∀ x, f x ∈ Set.Icc 0 a)
    (hg : eLpNorm g p μ ≤ ENNReal.ofReal b) :
    eLpNorm (f * g) p μ ≤ ENNReal.ofReal (a * b) := by
  rw [ENNReal.ofReal_mul ha]
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) p)
    (mul_le_mul_right hg _)
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (hf x).1]
  exact mul_le_mul_of_nonneg_right (hf x).2 (norm_nonneg _)

theorem cube (ha : 0 ≤ a) (hf₀ : ∀ x, 0 ≤ f x) (hf : eLpNorm f 6 μ ≤ ENNReal.ofReal a) :
    eLpNorm (fun x => f x ^ 3) 2 μ ≤ ENNReal.ofReal (a ^ 3) := by
  have he := eLpNorm_norm_rpow (μ := μ) (p := 2) f (by norm_num : (0:ℝ) < 3)
  simp only [Real.rpow_ofNat, ENNReal.rpow_ofNat, ENNReal.ofReal_ofNat,
    Real.norm_of_nonneg (hf₀ _),show (2:ℝ≥0∞)*3 = 6 by norm_num] at he
  rw [he,ENNReal.ofReal_pow ha]
  exact pow_le_pow_left₀ zero_le hf _

end Curvature.DivCurl.Recovery.Estimates
