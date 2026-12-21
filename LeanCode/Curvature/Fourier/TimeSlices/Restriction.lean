import Curvature.Fourier.Background.MixedIntegral
import Curvature.Fourier.ProductL2
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Integrating a square-integrable function on a set of finite measure

For Lemma 4.41 (`st:fourier:integrate-slices`), this is a real
continuous linear map on the slice space, with the exact factor
given by the square root of the measure.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


variable {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ν : Measure Y} {C : Set Y}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem finite_integral {f : Y → E} (hf : MemLp f 2 ν) (hC : ν C < ⊤) :
    IntegrableOn f C ν := by
  letI : IsFiniteMeasure (ν.restrict C) := isFiniteMeasure_restrict.mpr hC.ne
  exact (hf.restrict C).integrable (by norm_num)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem finite_norm {f : Y → E} (hf : MemLp f 2 ν) (hC : ν C < ⊤) :
    (∫ y in C, ‖f y‖ ∂ν) ≤ (ν C ^ (1 / 2 : ℝ)).toReal * (eLpNorm f 2 ν).toReal := by
  letI : IsFiniteMeasure (ν.restrict C) := isFiniteMeasure_restrict.mpr hC.ne
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (hf.restrict C).1
  rw [Measure.restrict_apply_univ,ENNReal.toReal_one,ENNReal.toReal_ofNat,
    show (1:ℝ)/1 - 1/2 = 1/2 by norm_num,mul_comm] at hh
  have he := hh.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC.ne) hf.2.ne) he
  rwa [ENNReal.toReal_mul,eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm (hf.restrict C).1] at ht

def restrictionLinear (hC : ν C < ⊤) : Lp E 2 ν →ₗ[ℝ] E where
  toFun f := ∫ y in C, f y ∂ν
  map_add' f g := by
    refine (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))).trans ?_
    exact integral_add (finite_integral (Lp.memLp f) hC) (finite_integral (Lp.memLp g) hC)
  map_smul' c f := by
    refine (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))).trans ?_
    exact integral_smul c _

def restriction (hC : ν C < ⊤) : Lp E 2 ν →L[ℝ] E :=
  (restrictionLinear hC).mkContinuous (ν C ^ (1 / 2 : ℝ)).toReal fun f => by
    rw [Lp.norm_def]
    exact (norm_integral_le_integral_norm _).trans (finite_norm (Lp.memLp f) hC)

omit [CompleteSpace E] in
theorem restriction_apply (hC : ν C < ⊤) (f : Lp E 2 ν) :
    restriction hC f = ∫ y in C, f y ∂ν := rfl

omit [CompleteSpace E] in
theorem restriction_bound (hC : ν C < ⊤) :
    ‖restriction (E := E) hC‖ ≤ (ν C ^ (1 / 2 : ℝ)).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f => ?_
  rw [restriction_apply,Lp.norm_def]
  exact (norm_integral_le_integral_norm _).trans (finite_norm (Lp.memLp f) hC)

end Curvature.Fourier.TimeSlices
