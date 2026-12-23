import Curvature.Measure.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Hölder bounds for lengths and interval integrals

Part 19, `st:xb-198:holder`. The product estimate holds for lengths of
sections in any two normed groups and all exponents with the reciprocal
identity, including the endpoints. The interval estimate is the same
inequality with a constant second factor. At exponent one the power of
the interval length has exponent zero and is one, also for a null interval.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Terminal.Lengths

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : X → E} {g : X → F} {p q r : ℝ≥0∞}

/-- The product of two lengths, with the real bound between the finite norms. -/
theorem product (he : r⁻¹ = p⁻¹ + q⁻¹) (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => ‖f x‖ * ‖g x‖) r μ ∧
      (eLpNorm (fun x => ‖f x‖ * ‖g x‖) r μ).toReal ≤
        (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  obtain ⟨hm,hb,_⟩ := holder_norm_mul_norm he.symm hf hg
  refine ⟨hm,?_⟩
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top hf.2 hg.2).ne hb

theorem reciprocal_six_three : (2:ℝ≥0∞)⁻¹ = 6⁻¹ + 3⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
  norm_num

theorem product_six_three (hf : MemLp f 6 μ) (hg : MemLp g 3 μ) :
    MemLp (fun x => ‖f x‖ * ‖g x‖) 2 μ ∧
      (eLpNorm (fun x => ‖f x‖ * ‖g x‖) 2 μ).toReal ≤
        (eLpNorm f 6 μ).toReal * (eLpNorm g 3 μ).toReal :=
  product reciprocal_six_three hf hg

theorem product_top_two (hf : MemLp f ⊤ μ) (hg : MemLp g 2 μ) :
    MemLp (fun x => ‖f x‖ * ‖g x‖) 2 μ ∧
      (eLpNorm (fun x => ‖f x‖ * ‖g x‖) 2 μ).toReal ≤
        (eLpNorm f ⊤ μ).toReal * (eLpNorm g 2 μ).toReal :=
  product (by simp) hf hg

/-- The power estimate on any finite measure. -/
theorem finite_power [IsFiniteMeasure μ] {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable f μ ∧
      (∫ x, ‖f x‖ ∂μ) ^ p ≤ μ.real univ ^ (p - 1) * ∫ x, ‖f x‖ ^ p ∂μ := by
  have h0 : 0 < p := by linarith
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := by rwa [ENNReal.one_le_ofReal]
  have hi : Integrable f μ := memLp_one_iff_integrable.mp (hf.mono_exponent h1)
  refine ⟨hi,?_⟩
  have hN : 0 ≤ ∫ x, ‖f x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hS : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg fun _ => by positivity
  have hL : 0 ≤ μ.real univ := measureReal_nonneg
  have hb := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1 hf.1
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simpa using h0) ENNReal.ofReal_ne_top,
    eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm hi,
    ENNReal.toReal_ofReal h0.le,ENNReal.toReal_one,← ENNReal.ofReal_toReal (measure_ne_top μ univ),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by rw [div_one,sub_nonneg]; exact (div_le_one h0).mpr hp),
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb
  refine (Real.rpow_le_rpow hN hb h0.le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hS,
    ← Real.rpow_mul ENNReal.toReal_nonneg,inv_mul_cancel₀ h0.ne',Real.rpow_one,mul_comm]
  refine le_of_eq (congrArg (fun a : ℝ => μ.real univ ^ a * _) ?_)
  field_simp

/-- The interval estimate for finite exponents, including `p = 1`. No
order hypothesis on the bounded set is needed. -/
theorem interval {I : Set ℝ} (hI : Bornology.IsBounded I) {p : ℝ} (hp : 1 ≤ p) {w : ℝ → E}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict I)) :
    IntegrableOn w I ∧
      (∫ t in I, ‖w t‖) ^ p ≤ volume.real I ^ (p - 1) * ∫ t in I, ‖w t‖ ^ p := by
  letI : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hI.measure_lt_top.ne
  have h := finite_power hp hw
  rwa [measureReal_restrict_apply_univ] at h

/-- At exponent one the factor is one. -/
theorem interval_one {I : Set ℝ} {w : ℝ → E} (hw : MemLp w 1 (volume.restrict I)) :
    IntegrableOn w I ∧ (∫ t in I, ‖w t‖) ^ (1:ℝ) ≤ 1 * ∫ t in I, ‖w t‖ ^ (1:ℝ) :=
  ⟨memLp_one_iff_integrable.mp hw,by simp⟩

end Curvature.Terminal.Lengths
