import Curvature.Strichartz.Potential.Basic

/-!
# The exact far kernel norm

For step 2 of `st:strichartz-abs-a:hedberg` change the centre
before applying the radial formula. The exponent in the tail is
strictly less than −1. Its endpoint is a null singleton on the ray.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strichartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α R p b : ℝ} {f : E → ℂ}

local notation "d" => (finrank ℝ E : ℝ)

def farCost (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (α p : ℝ) :=
  (sigma E / (((finrank ℝ E : ℝ) - α) * p.conjExponent - finrank ℝ E)) ^ (1 / p.conjExponent)

theorem tail_exponent {n : ℝ} (ha : 0 < α) (hp : 1 < p) (h : p < n/α) :
    n < (n-α) * p.conjExponent := by
  rw [Real.conjExponent,← mul_div_assoc,lt_div_iff₀ (sub_pos.mpr hp)]
  linarith only [(lt_div_iff₀ ha).mp h]

theorem farCost_pos (ha : 0 < α) (hp : 1 < p) (h : p < d/α) : 0 < farCost E α p :=
  Real.rpow_pos_of_pos (div_pos (sigma_pos E) (sub_pos.mpr (tail_exponent ha hp h))) _

theorem tail_integral (x : E) (hR : 0 < R) (hb : d < b) :
    (∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (‖x-y‖ ^ (-b))) =
      ENNReal.ofReal (sigma E / (b-d) * R ^ (-(b-d))) := by
  let φ := (Ici R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ (-b)))
  have hφ : Measurable φ := (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ici
  have he : (ball x R)ᶜ.indicator (fun y => ENNReal.ofReal (‖x-y‖ ^ (-b))) =
      fun y => φ ‖x-y‖ := by
    funext y
    have hh : y ∈ (ball x R)ᶜ ↔ ‖x-y‖ ∈ Ici R := by
      rw [mem_compl_iff,mem_ball,dist_comm,dist_eq_norm,not_lt,mem_Ici]
    by_cases h : ‖x-y‖ ∈ Ici R
    · exact (indicator_of_mem (hh.mpr h) _).trans (indicator_of_mem h (fun r : ℝ => ENNReal.ofReal (r ^ (-b)))).symm
    exact (indicator_of_notMem (mt hh.mp h) _).trans (indicator_of_notMem h (fun r : ℝ => ENNReal.ofReal (r ^ (-b)))).symm
  rw [← lintegral_indicator measurableSet_ball.compl,he,
    lintegral_sub_left_eq_self (fun y : E => φ ‖y‖) x,radial E hφ]
  have hi : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * φ r) =
      ∫⁻ r in Ici R, ENNReal.ofReal (r ^ (-(b-d)-1)) := by
    rw [← Measure.restrict_restrict_of_subset (μ := volume) (Ici_subset_Ioi.mpr hR),
      ← lintegral_indicator measurableSet_Ici]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    by_cases h : r ∈ Ici R
    · have hdim : 1 ≤ finrank ℝ E := finrank_pos_iff.mpr inferInstance
      rw [show φ r = _ from indicator_of_mem h _,indicator_of_mem h,
        ← ENNReal.ofReal_mul (by positivity),← Real.rpow_natCast,
        Nat.cast_sub hdim,Nat.cast_one,← Real.rpow_add hr']
      congr 2
      ring
    simp [φ,h]
  have hσ := sigma_pos E
  have hp := sub_pos.mpr hb
  rw [hi,power_integral_tail_closed hp hR,ENNReal.ofReal_rpow_of_pos hR,
    ← ENNReal.ofReal_div_of_pos hp,← ENNReal.ofReal_mul hσ.le]
  congr 1
  ring

theorem far_norm (x : E) (ha : 0 < α) (hp : 1 < p) (h : p < d/α) (hR : 0 < R) :
    (∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (kernel α (x-y)) ^ p.conjExponent) ^
        (1 / p.conjExponent) = ENNReal.ofReal (farCost E α p * R ^ (α - d/p)) := by
  have hc := Real.HolderConjugate.conjExponent hp
  have hq := hc.symm.pos
  have hd := tail_exponent ha hp h
  have he : (∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (kernel α (x-y)) ^ p.conjExponent) =
      ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (‖x-y‖ ^ (-((d-α)*p.conjExponent))) := by
    refine setLIntegral_congr_fun measurableSet_ball.compl fun y hy => ?_
    have hxy : R ≤ ‖x-y‖ := by rw [← dist_eq_norm,dist_comm]; exact not_lt.mp (mt mem_ball.mpr hy)
    rw [kernel_away α (norm_pos_iff.mp (hR.trans_le hxy)),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,← Real.rpow_mul (norm_nonneg _),
      ← neg_mul,neg_sub]
  have hσ := sigma_pos E
  have hd' := sub_pos.mpr hd
  have hi : -((d-α)*p.conjExponent - d) * (1 / p.conjExponent) = α - d/p := by
    rw [neg_sub,sub_mul,one_div,mul_assoc (d-α),mul_inv_cancel₀ hq.ne',mul_one,
      ← hc.one_sub_inv,div_eq_mul_inv]
    ring
  rw [he,tail_integral x hR hd,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hR.le,hi]
  rfl

theorem far (ha : 0 < α) (hp : 1 < p) (h : p < d/α)
    (hf : AEStronglyMeasurable f volume) (x : E) (hR : 0 < R) :
    (∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (kernel α (x-y)) * ‖f y‖ₑ) ≤
      ENNReal.ofReal (farCost E α p * R ^ (α - d/p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  rw [← far_norm x ha hp h hR]
  have hm : Measurable (fun y => ENNReal.ofReal (kernel α (x-y))) :=
    ((kernel_measurable α).comp (measurable_const.sub measurable_id)).ennreal_ofReal
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ (Real.HolderConjugate.conjExponent hp).symm
    hm.aemeasurable hf.restrict.enorm).trans (mul_le_mul_right ?_ _)
  rw [← finite_norm (zero_lt_one.trans hp)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end Curvature.Strichartz
