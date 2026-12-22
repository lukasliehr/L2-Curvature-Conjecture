import Curvature.Strichartz.Maximal.Conventions

/-!
# Real powers of extended superlevels

For step 4 of `sc:strichartz:maximal` the height may be infinite.
Use the same weighted identity once for the half-maximal height and
once for the original magnitude, with the latter as its own weight.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Strichartz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ}

theorem power_norm {E : Type*} [ENorm E] (f : X → E) (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le,one_div,ENNReal.rpow_inv_rpow hp.ne']

theorem weighted_layers [SFinite μ] {u w : X → ℝ≥0∞}
    (hu : Measurable u) (hw : Measurable w) (hp : 0 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p-1)) *
        ∫⁻ x in {x | ENNReal.ofReal t < u x}, w x ∂μ) =
      (∫⁻ x, u x ^ p * w x ∂μ) / ENNReal.ofReal p := by
  let S := {z : ℝ × X | ENNReal.ofReal z.1 < u z.2}
  let G := S.indicator (fun z => ENNReal.ofReal (z.1 ^ (p-1)) * w z.2)
  have hs : MeasurableSet S := measurableSet_lt measurable_fst.ennreal_ofReal (hu.comp measurable_snd)
  have hG : Measurable G :=
    ((measurable_fst.pow_const _).ennreal_ofReal.mul (hw.comp measurable_snd)).indicator hs
  have he (t : ℝ) : ENNReal.ofReal (t ^ (p-1)) *
      (∫⁻ x in {x | ENNReal.ofReal t < u x}, w x ∂μ) = ∫⁻ x, G (t,x) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (measurableSet_lt measurable_const hu)]
    exact lintegral_congr fun x => by
      by_cases h : ENNReal.ofReal t < u x <;> simp [G,S,indicator,h]
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun t x => G (t,x)) hG.aemeasurable,div_eq_mul_inv,
    ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')]
  refine lintegral_congr fun x => ?_
  have hi : (fun t => G (t,x)) = {t : ℝ | ENNReal.ofReal t < u x}.indicator
      (fun t => ENNReal.ofReal (t ^ (p-1)) * w x) := by
    funext t
    by_cases h : ENNReal.ofReal t < u x <;> simp [G,S,indicator,h]
  have hS : MeasurableSet {t : ℝ | ENNReal.ofReal t < u x} :=
    measurableSet_lt measurable_id.ennreal_ofReal measurable_const
  rw [hi,setLIntegral_indicator hS,
    inter_comm,lintegral_mul_const _ (by fun_prop)]
  change (∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal t < u x}, ENNReal.ofReal (t ^ (p-1))) * w x = _
  rw [power_integral hp,div_eq_mul_inv,mul_right_comm]

theorem half_layers [SFinite μ] {u : X → ℝ≥0∞} (hu : Measurable u) (hp : 0 < p) :
    (∫⁻ x, (u x / 2) ^ p ∂μ) = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p-1)) *
        μ {x | ENNReal.ofReal t < u x / 2} := by
  have h := weighted_layers (μ := μ) (u := fun x => u x / 2)
    (w := fun _ => 1) (hu.div_const _) measurable_const hp
  simp only [setLIntegral_const,one_mul,mul_one] at h
  rw [h,ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]

theorem input_layers [SFinite μ] {f : X → ℂ} (hf : Measurable f) (hp : 1 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p-1-1)) *
      ∫⁻ x in {x | ENNReal.ofReal t < ‖f x‖ₑ}, ‖f x‖ₑ ∂μ) =
    eLpNorm f (ENNReal.ofReal p) μ ^ p / ENNReal.ofReal (p-1) := by
  rw [weighted_layers hf.enorm hf.enorm (sub_pos.mpr hp),power_norm f (zero_lt_one.trans hp)]
  refine congrArg (· / ENNReal.ofReal (p-1)) (lintegral_congr fun x => ?_)
  rw [show ‖f x‖ₑ ^ p = ‖f x‖ₑ ^ (p-1) * ‖f x‖ₑ from by
    simpa using ENNReal.rpow_add_of_nonneg (x := ‖f x‖ₑ) (p-1) 1
      (sub_nonneg.mpr hp.le) zero_le_one]

end Curvature.Strichartz
