import Curvature.Analysis.PositivePowers
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Normalization of the quadratic interpolation integral

Definition 23.26. Keep the same real constant and its extended
integral representation for the two resolvent calculations.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Interpolation

def kernel (s t : ℝ) : ℝ := t ^ (1-2*s) / (1+t^2)
def c (s : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), kernel s t

variable {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)

theorem kernel_nonneg (s : ℝ) : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] kernel s := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  change 0 ≤ kernel s t
  unfold kernel
  positivity

theorem kernel_measurable (s : ℝ) : Measurable (kernel s) :=
  (measurable_id.pow_const _).div (measurable_const.add (measurable_id.pow_const (2:ℕ)))

include hs
theorem extended_upper :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (kernel s t)) ≤
      ENNReal.ofReal (1/(2-2*s) + 1/(2*s)) := by
  have ha : 0 < 2-2*s := by linarith [hs.2]
  have hb : 0 < 2*s := by linarith [hs.1]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  · have hh := (power_integral_endpoints ha (zero_le_one : (0:ℝ) ≤ 1)).1
    rw [ENNReal.ofReal_one,ENNReal.one_rpow,show 2-2*s-1 = 1-2*s by ring] at hh
    rw [ENNReal.ofReal_div_of_pos ha,ENNReal.ofReal_one,← hh]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
    exact div_le_self (Real.rpow_nonneg ht.1.le _) (le_add_of_nonneg_right (sq_nonneg _))
  · have hh := power_integral_tail hb (one_pos : (0:ℝ) < 1)
    rw [ENNReal.ofReal_one,ENNReal.one_rpow] at hh
    rw [ENNReal.ofReal_div_of_pos hb,ENNReal.ofReal_one,← hh]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal ?_
    have ht' : 0 < t := zero_lt_one.trans ht
    calc
      kernel s t ≤ t ^ (1-2*s) / t^2 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg ht'.le _) (sq_pos_of_pos ht')
          (le_add_of_nonneg_left zero_le_one)
      _ = t ^ (-(2*s)-1) := by
        rw [← Real.rpow_two,← Real.rpow_sub ht',show 1-2*s-2 = -(2*s)-1 by ring]

theorem integrable_kernel : IntegrableOn (kernel s) (Ioi 0) :=
  ⟨(kernel_measurable _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (kernel_nonneg s)).mpr
      ((extended_upper hs).trans_lt ENNReal.ofReal_lt_top)⟩

theorem extended_c : ENNReal.ofReal (c s) =
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (kernel s t) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_kernel hs) (kernel_nonneg s)

theorem c_bounds : 1/10 ≤ c s ∧ c s ≤ 1/(2-2*s) + 1/(2*s) := by
  have ha : 0 < 2-2*s := by linarith [hs.2]
  have hb : 0 < 2*s := by linarith [hs.1]
  have hh : ENNReal.ofReal (1/10) ≤ ENNReal.ofReal (c s) := by
    rw [extended_c hs]
    have hm : Icc (1:ℝ) 2 ⊆ Ioi 0 := fun _ h => zero_lt_one.trans_le h.1
    have hc : ENNReal.ofReal (1/10) =
        ∫⁻ _ in Icc (1:ℝ) 2, ENNReal.ofReal (1/10) := by
      rw [setLIntegral_const,Real.volume_Icc]
      norm_num
    rw [hc]
    refine le_trans ?_ (lintegral_mono_set hm)
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal ?_
    have ht' := zero_lt_one.trans_le ht.1
    have hx : 1/2 ≤ t ^ (1-2*s) := calc
      1/2 ≤ 1/t := one_div_le_one_div_of_le ht' ht.2
      _ = t ^ (-1:ℝ) := by rw [Real.rpow_neg_one,one_div]
      _ ≤ t ^ (1-2*s) := Real.rpow_le_rpow_of_exponent_le ht.1 (by linarith)
    unfold kernel
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ ht'.le ht.2 2]
  rw [ENNReal.ofReal_le_ofReal_iff'] at hh
  refine ⟨hh.resolve_right (by norm_num),?_⟩
  have hu := extended_upper hs
  rw [← extended_c hs] at hu
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu

theorem c_pos : 0 < c s := lt_of_lt_of_le (by norm_num) (c_bounds hs).1

end Curvature.Interpolation
