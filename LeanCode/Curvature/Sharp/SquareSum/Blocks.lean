import Curvature.Sharp.SquareSum.Integral

/-!
# Single-frequency-block estimates

Lemma 23.7(e). These bounds apply at every comparison order
independently of the given input order, including for localized
classes whose higher regularity has not yet been established.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

variable (C : Cutoff) {r : ℝ} (s : ℝ) {j N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem estimate {b : X → ℝ} {a L : ℝ} (ha : 0 ≤ a)
    (hb : ∀ ξ, b ξ ∈ Icc (0:ℝ) 1) (h : ∀ ξ, b ξ ≠ 0 → a ≤ L * weight ξ ^ s)
    (hL : 0 ≤ L) (u : X → E) :
    ENNReal.ofReal a * eLpNorm (fun ξ => b ξ • u ξ) 2 volume ≤
      ENNReal.ofReal L * hSize s u := by
  rw [← Real.enorm_of_nonneg ha,← eLpNorm_const_smul,hSize]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun ξ => ?_) _
  rw [Pi.smul_apply,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg ha,
    Real.norm_of_nonneg (hb ξ).1,Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) s).le,
    ← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hh : b ξ = 0
  · rw [hh,mul_zero]
    exact mul_nonneg hL (Real.rpow_pos_of_pos (weight_pos ξ) s).le
  exact (mul_le_of_le_one_right ha (hb ξ).2).trans (h ξ hh)

theorem block_estimate (j : ℕ) (f : H r E) :
    ENNReal.ofReal (scale j ^ s) * ‖block C j f‖ₑ ≤
      ENNReal.ofReal ((14:ℝ)^|s|) * hSize s f.frequency := by
  rw [block_norm]
  exact estimate s (Real.rpow_pos_of_pos (scale_pos j) s).le (p_range C j)
    (fun _ h => (core_power (p_mem C h) s).1) (by positivity) _

theorem enlarged_estimate (N j : ℕ) (f : H r E) :
    ENNReal.ofReal (scale j ^ s) * ‖enlarged C N j f‖ₑ ≤
      ENNReal.ofReal ((2:ℝ)^(((N:ℝ)+4)*|s|)) * hSize s f.frequency := by
  rw [enlarged_norm]
  exact estimate s (Real.rpow_pos_of_pos (scale_pos j) s).le (wide_range C N j)
    (fun _ h => (band_power (wide_mem C h) s).1) (by positivity) _

theorem localized_estimate {u : L2Class 2 E} (h : Localized N j u) :
    hSize s (𝓕 u : L2Class 2 E) ≤
      ENNReal.ofReal ((2:ℝ)^(((N:ℝ)+4)*|s|) * scale j ^ s) * ‖u‖ₑ := by
  have he : ‖u‖ₑ = eLpNorm (𝓕 u : L2Class 2 E) 2 volume :=
    ((Lp.fourierTransformₗᵢ X E).enorm_map u).symm.trans (Lp.enorm_def _)
  rw [he,hSize]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
  filter_upwards [h] with ξ hξ
  by_cases hh : ξ ∈ band N j
  · rw [norm_smul,Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) s).le]
    exact mul_le_mul_of_nonneg_right (band_power (band_mono (Nat.le_succ N) j hh) s).2
      (norm_nonneg _)
  · rw [hξ hh,smul_zero,norm_zero,mul_zero]

theorem localized_finite {u : L2Class 2 E} (h : Localized N j u) :
    hSize s (𝓕 u : L2Class 2 E) < ⊤ :=
  (localized_estimate s h).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)

theorem localized_lift {u : L2Class 2 E} (h : Localized N j u) :
    ∃! f : H s E, f.frequency =ᵐ[volume] (𝓕 u : L2Class 2 E) :=
  (finite_iff (Lp.aestronglyMeasurable _)).mp (localized_finite s h)

end Curvature.Sharp
