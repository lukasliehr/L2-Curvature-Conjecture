import Curvature.Measure.RealHolder
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Hölder bounds used on faces

Lemma `st:xb-115:holder`. The scalar factor may be real or complex and the
second factor lies in a normed space over the same scalars. This includes
products of a real and a complex function. The integral bound uses only the
norm of the function on the restricted measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.AngularCutoff.Holder

variable {P E 𝕜 : Type*} [MeasurableSpace P] {μ : Measure P} [NormedAddCommGroup E]
    [RCLike 𝕜] [NormedSpace 𝕜 E] {p q r : ℝ≥0∞}

/-- The product of two functions, with extended and real norms. -/
theorem product (h : p⁻¹ + q⁻¹ = r⁻¹) {f : P → 𝕜} {g : P → E} (hf : MemLp f p μ)
    (hg : MemLp g q μ) :
    MemLp (fun x => f x • g x) r μ ∧
    eLpNorm (fun x => f x • g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ ∧
    (eLpNorm (fun x => f x • g x) r μ).toReal ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  obtain ⟨hm, hb, hfin, -⟩ := holder_of_ae_le_mul h hf hg (hf.1.smul hg.1) zero_le_one
    (.of_forall fun x => by rw [one_mul, ← norm_smul]; rfl)
  rw [ENNReal.ofReal_one, one_mul] at hb hfin
  exact ⟨hm, hb, (ENNReal.toReal_mono hfin.ne hb).trans_eq ENNReal.toReal_mul⟩

/-- Products of two factors in `L⁴`, and of factors in `L∞` and `L²`. -/
theorem face_products (f f' : P → 𝕜) (g : P → E) :
    (MemLp f 4 μ → MemLp g 4 μ → MemLp (fun x => f x • g x) 2 μ ∧
      (eLpNorm (fun x => f x • g x) 2 μ).toReal ≤
        (eLpNorm f 4 μ).toReal * (eLpNorm g 4 μ).toReal) ∧
    (MemLp f' ⊤ μ → MemLp g 2 μ → MemLp (fun x => f' x • g x) 2 μ ∧
      (eLpNorm (fun x => f' x • g x) 2 μ).toReal ≤
        (eLpNorm f' ⊤ μ).toReal * (eLpNorm g 2 μ).toReal) := by
  have h₄ : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have h₂ : (⊤ : ℝ≥0∞)⁻¹ + 2⁻¹ = 2⁻¹ := by rw [ENNReal.inv_top, zero_add]
  exact ⟨fun hf hg => ⟨(product h₄ hf hg).1, (product h₄ hf hg).2.2⟩,
    fun hf hg => ⟨(product h₂ hf hg).1, (product h₂ hf hg).2.2⟩⟩

omit [NormedSpace 𝕜 E] in
/-- Cauchy--Schwarz on a set of finite measure, including null sets. -/
theorem set_integral {A : Set P} (hA : μ A < ∞) {h : P → E} (hh : MemLp h 2 (μ.restrict A)) :
    Integrable h (μ.restrict A) ∧
    ∫ x in A, ‖h x‖ ∂μ ≤
      (μ A).toReal ^ (1 / 2 : ℝ) * (eLpNorm h 2 (μ.restrict A)).toReal := by
  letI : IsFiniteMeasure (μ.restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hi : Integrable h (μ.restrict A) := hh.integrable one_le_two
  refine ⟨hi, ?_⟩
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict A) (p := 1) (q := 2)
    one_le_two hh.1
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    eLpNorm_one_eq_lintegral_enorm] at hb
  rw [integral_norm_eq_lintegral_enorm hi.1, ENNReal.toReal_rpow, ← ENNReal.toReal_mul, mul_comm]
  have he : (1 / 1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [he] at hb
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hh.2.ne
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA.ne)) hb

omit [NormedSpace 𝕜 E] in
/-- The interval `[0,t]` with Lebesgue measure, including `t = 0`. -/
theorem interval_integral {t : ℝ} (ht : 0 ≤ t) {h : ℝ → E}
    (hh : MemLp h 2 (volume.restrict (Icc 0 t))) :
    (volume (Icc 0 t)).toReal = t ∧ Integrable h (volume.restrict (Icc 0 t)) ∧
    ∫ x in Icc 0 t, ‖h x‖ ≤ √t * (eLpNorm h 2 (volume.restrict (Icc 0 t))).toReal := by
  have hv : (volume (Icc 0 t)).toReal = t := by
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht]
  obtain ⟨hi, hb⟩ := set_integral (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hh
  rw [hv, ← Real.sqrt_eq_rpow] at hb
  exact ⟨hv, hi, hb⟩

end Curvature.AngularCutoff.Holder
