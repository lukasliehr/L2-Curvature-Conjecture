import Curvature.Initial.Bounds.Frequency
import Curvature.Measure.Coarea.Polar

/-!
# Frequency representatives and exceptional rays

Definition 63.3, `st:scalar-assembly:setting` (N1),(N3).
The exceptional directions are determined by the spectral input
alone. A change of representative gives one exceptional set valid
simultaneously for all spatial points and all amplitudes.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space σ)
open Bounds (D)
open Coarea.Polar (radial weight polar_nonneg)

def radius (h : D) : ℝ := h.property.choose

theorem radius_pos (h : D) : 0 < radius h := h.property.choose_spec.1

theorem support (h : D) : ∀ᵐ ξ ∂volume, radius h < ‖ξ‖ → h.val ξ = 0 :=
  h.property.choose_spec.2

def rep (h : D) := (closedBall 0 (radius h)).indicator (⇑h.val)

theorem rep_measurable (h : D) : Measurable (rep h) :=
  (Lp.stronglyMeasurable h.val).measurable.indicator measurableSet_closedBall

theorem rep_off (h : D) {ξ : Space} (hξ : radius h < ‖ξ‖) : rep h ξ = 0 :=
  indicator_of_notMem (fun hz => hξ.not_ge (mem_closedBall_zero_iff.mp hz)) _

theorem rep_ae (h : D) : rep h =ᵐ[volume] h.val := by
  filter_upwards [support h] with ξ he
  rcases le_or_gt ‖ξ‖ (radius h) with hξ|hξ
  · exact indicator_of_mem (mem_closedBall_zero_iff.mpr hξ) _
  exact (rep_off h hξ).trans (he hξ).symm

theorem L1_le (h : D) (R : ℝ) (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h.val ξ = 0) :
    eLpNorm h.val 1 volume ≤ volume (closedBall (0:Space) R) ^ (1/2:ℝ) * ‖h.val‖ₑ := by
  let B := closedBall (0:Space) R
  letI : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have he : B.indicator (⇑h.val) =ᵐ[volume] h.val := by
    filter_upwards [hs] with ξ he
    by_cases hz : ξ ∈ B
    · exact indicator_of_mem hz _
    exact (indicator_of_notMem hz _).trans (he
      (lt_of_not_ge (fun hh => hz (mem_closedBall_zero_iff.mpr hh)))).symm
  have hi := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    ((Lp.memLp h.val).restrict B).1
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (show MeasurableSet B from measurableSet_closedBall),
    ← eLpNorm_indicator_eq_eLpNorm_restrict (show MeasurableSet B from measurableSet_closedBall),
    eLpNorm_congr_ae he,eLpNorm_congr_ae he,Measure.restrict_apply_univ,← Lp.enorm_def,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,show (1/1-1/2:ℝ) = 1/2 by norm_num,mul_comm] at hi
  exact hi

def rayMass (f : Space → ℂ) (w : Sphere) :=
  ∫⁻ r, weight (fun ξ => ‖f ξ‖ₑ) (r,w) ∂radial

def exceptional (f : Space → ℂ) := {w | rayMass f w = ⊤}

variable {f g : Space → ℂ}

theorem rayMass_measurable (hf : Measurable f) : Measurable (rayMass f) :=
  (polar_nonneg hf.enorm).2.2.2

theorem rayMass_integral (hf : Measurable f) :
    (∫⁻ w, rayMass f w ∂σ) = eLpNorm f 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  exact (polar_nonneg hf.enorm).2.1.symm

theorem finite_rays (hf : Measurable f) (hi : Integrable f) :
    ∀ᵐ w ∂σ, rayMass f w < ⊤ :=
  ae_lt_top (rayMass_measurable hf) (by
    rw [rayMass_integral hf]
    exact (memLp_one_iff_integrable.mpr hi).2.ne)

theorem exceptional_null (hf : Measurable f) (hi : Integrable f) :
    MeasurableSet (exceptional f) ∧ σ (exceptional f) = 0 := by
  refine ⟨measurableSet_eq_fun (rayMass_measurable hf) measurable_const,?_⟩
  simpa only [exceptional,not_not,ne_eq] using ae_iff.mp ((finite_rays hf hi).mono fun _ hw => hw.ne)

theorem ray_ae (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[volume] g) :
    ∀ᵐ w ∂σ, (fun r : ℝ => f (r • w.val)) =ᵐ[radial] fun r => g (r • w.val) := by
  have hm := hf.sub hg
  have hz : (∫⁻ w, rayMass (f-g) w ∂σ) = 0 := by
    rw [rayMass_integral hm,eLpNorm_congr_ae (show f-g =ᵐ[volume] 0 from
      he.mono fun _ h => sub_eq_zero.mpr h),eLpNorm_zero]
  filter_upwards [(lintegral_eq_zero_iff (rayMass_measurable hm)).mp hz] with w hw
  have hm' : Measurable (fun r => weight (fun ξ => ‖(f-g) ξ‖ₑ) (r,w)) :=
    (Coarea.Polar.measurable_weight hm.enorm).comp (measurable_id.prodMk measurable_const)
  filter_upwards [(lintegral_eq_zero_iff hm').mp hw,
    ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr hpos
  have hr' : 0 < r := hpos
  rw [weight,Pi.zero_apply,mul_eq_zero,or_iff_right (ENNReal.ofReal_pos.mpr
    (sq_pos_of_pos hr')).ne',enorm_eq_zero,Pi.sub_apply,sub_eq_zero] at hr
  exact hr

end Curvature.Initial.ScalarAssembly
