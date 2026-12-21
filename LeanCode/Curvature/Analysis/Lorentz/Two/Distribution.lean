import Curvature.Analysis.Lorentz.Product

/-!
# Distribution formula for the second Lorentz index

Part 3, Lemma 11.24 (st:cz-a:lorentz-two). Both positive rays use
ordinary Lebesgue measure. The weighted layer-cake identity allows
zero weights against infinite heights and infinite superlevels.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Lorentz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem weighted_square (μ : Measure X) [SFinite μ] {w u : X → ℝ≥0∞}
    (hw : Measurable w) (hu : Measurable u) :
    (∫⁻ x, w x * u x ^ 2 ∂μ) =
      ∫⁻ a in Ioi (0 : ℝ), 2 * ENNReal.ofReal a *
        ∫⁻ x in {x | ENNReal.ofReal a < u x}, w x ∂μ := by
  let F : X → ℝ → ℝ≥0∞ := fun x a =>
    if ENNReal.ofReal a < u x then w x * (2 * ENNReal.ofReal a) else 0
  have hm : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd.ennreal_ofReal (hu.comp measurable_fst))
      ((hw.comp measurable_fst).mul (measurable_const.mul measurable_snd.ennreal_ofReal))
      measurable_const
  have hf (x : X) : (∫⁻ a in Ioi (0 : ℝ), F x a) = w x * u x ^ 2 := by
    have h : F x = {a : ℝ | ENNReal.ofReal a < u x}.indicator
        (fun a => w x * (2 * ENNReal.ofReal a)) := by
      ext1 a
      simp only [F,indicator,mem_setOf_eq]
    have hi := power_integral (show (0:ℝ) < 2 by norm_num) (u x)
    norm_num [ENNReal.rpow_two] at hi
    rw [h,setLIntegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      inter_comm,lintegral_const_mul _ (show Measurable (fun a : ℝ => 2 * ENNReal.ofReal a) from
        measurable_const.mul ENNReal.measurable_ofReal),
      lintegral_const_mul _ ENNReal.measurable_ofReal]
    congr 1
    rw [show (∫⁻ a in Ioi (0:ℝ) ∩ {a | ENNReal.ofReal a < u x}, ENNReal.ofReal a) = _
      from hi,mul_comm,ENNReal.div_mul_cancel (by norm_num) (by simp)]
  simp_rw [← hf]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro a
  rw [← lintegral_const_mul _ hw,← lintegral_indicator (measurableSet_lt measurable_const hu)]
  apply lintegral_congr
  intro x
  by_cases h : ENNReal.ofReal a < u x <;> simp [F,indicator,h,mul_comm]

variable {E : Type*} [NNNorm E] {p : ℝ}

theorem two_square_eq (μ : Measure X) (f : X → E) (p : ℝ) :
    two μ f p ^ 2 =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (2/p - 1)) * rearrangement μ f t ^ 2 := by
  rw [two_eq,← ENNReal.rpow_two,one_div,ENNReal.rpow_inv_rpow two_ne_zero]

theorem two_sq_distribution (μ : Measure X) (f : X → E) (hp : 0 < p) :
    two μ f p ^ 2 = ENNReal.ofReal p *
      ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal a * distribution μ f a ^ (2/p) := by
  have hq : 0 < 2/p := by positivity
  have hv : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (2 / p - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [two_square_eq,weighted_square _ hv (measurable_rearrangement μ f),
    ← lintegral_const_mul _ (show Measurable (fun a : ℝ => ENNReal.ofReal a *
      distribution μ f a ^ (2/p)) from ENNReal.measurable_ofReal.mul
      ((antitone_distribution μ f).measurable.pow_const _))]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  rw [Measure.restrict_restrict (measurableSet_lt measurable_const (measurable_rearrangement μ f)),
    inter_comm]
  change 2 * ENNReal.ofReal a * (∫⁻ t in
    {t : ℝ | 0 < t ∧ ENNReal.ofReal a < rearrangement μ f t},
    ENNReal.ofReal (t ^ (2/p - 1))) = _
  rw [superlevel_set μ f (mem_Ioi.mp ha).le,power_integral hq,div_eq_mul_inv]
  have hc : (2:ℝ≥0∞) * (ENNReal.ofReal (2/p))⁻¹ = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_inv_of_pos hq,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul
      (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    field_simp
  calc
    _ = (2 * (ENNReal.ofReal (2/p))⁻¹) *
        (ENNReal.ofReal a * distribution μ f a ^ (2/p)) := by ac_rfl
    _ = _ := by rw [hc]

theorem two_two (μ : Measure X) [SFinite μ] {f : X → E}
    (hf : Measurable (fun x => ‖f x‖ₑ)) : two μ f 2 = eLpNorm f 2 μ := by
  have he : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
  have hh := weighted_square μ (w := fun _ => 1) measurable_const hf
  simp only [one_mul,setLIntegral_const] at hh
  apply (ENNReal.strictMono_rpow_of_pos (show (0:ℝ) < 2 by norm_num)).injective
  simp only [ENNReal.rpow_two,he,two_sq_distribution μ f (by norm_num : (0:ℝ) < 2),
    div_self (by norm_num : (2:ℝ) ≠ 0),ENNReal.rpow_one,ENNReal.ofReal_ofNat,hh]
  rw [← lintegral_const_mul _ (show Measurable (fun a : ℝ => ENNReal.ofReal a *
    distribution μ f a) from ENNReal.measurable_ofReal.mul (antitone_distribution μ f).measurable)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a ha
  have hd : distribution μ f a = μ {x | ENNReal.ofReal a < ‖f x‖ₑ} := by
    change μ {x | a < (‖f x‖₊ : ℝ)} = μ {x | ENNReal.ofReal a < (‖f x‖₊ : ℝ≥0∞)}
    simp only [ENNReal.ofReal_lt_coe_iff (mem_Ioi.mp ha).le]
  simp only [hd,mul_assoc]

end Curvature.Lorentz
