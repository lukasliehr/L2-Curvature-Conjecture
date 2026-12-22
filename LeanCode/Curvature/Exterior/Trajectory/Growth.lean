import Curvature.Calculus.Gronwall
import Curvature.Exterior.Trajectory.Basic

/-!
# Growth of one spatial variation

For `st:fd094-1:trajectory`, the interval and the size parameter
are both bounded by two. First bound each variation without subtracting
its initial value. The final increment estimate will use the actual
length of the time segment.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Trajectory

open Harmonic (X)

variable {s b t A B : ℝ} {Z V : ℝ → X}

theorem scale_time (hs : s ∈ Ioc (0:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 2)
    (ht : t ∈ Icc 0 s) : b*t ≤ 4 :=
  (mul_le_mul hb.2 (ht.2.trans hs.2) ht.1 (by norm_num)).trans_eq (by norm_num)

theorem integral (hZ : ContinuousOn Z (Icc 0 s)) (hV : ContinuousOn V (Icc 0 s))
    (hd : ∀ t ∈ Ioo 0 s, HasDerivAt Z (V t) t) (ht : t ∈ Icc 0 s) :
    ‖Z t - Z 0‖ ≤ ∫ u in (0:ℝ)..t, ‖V u‖ := by
  have hh : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  have hi := (hV.mono hh).intervalIntegrable_of_Icc (μ := volume) ht.1
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hZ.mono hh)
    (fun u hu => hd u (Ioo_subset_Ioo_right ht.2 hu)) hi]
  exact intervalIntegral.norm_integral_le_integral_norm ht.1

theorem growth (hs : s ∈ Ioc (0:ℝ) 2) (hb : b ∈ Icc (0:ℝ) 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hZ : ContinuousOn Z (Icc 0 s))
    (hV : ContinuousOn V (Icc 0 s)) (h₀ : ‖Z 0‖ ≤ 1)
    (hd : ∀ t ∈ Ioo 0 s, HasDerivAt Z (V t) t)
    (hv : ∀ t ∈ Icc 0 s, ‖V t‖ ≤ A*b*‖Z t‖ + B*b)
    (ht : t ∈ Icc 0 s) :
    ‖Z t‖ ≤ (1+4*B) * Real.exp (4*A) := by
  have he (r : ℝ) (hr : r ∈ Icc 0 s) :
      ‖Z r‖ ≤ 1+4*B + A*b * ∫ u in (0:ℝ)..r, ‖Z u‖ := by
    have hh : Icc 0 r ⊆ Icc 0 s := Icc_subset_Icc_right hr.2
    have hi := ((hZ.norm.const_mul (A*b)).mono hh).intervalIntegrable_of_Icc
      (μ := volume) hr.1
    have hc : IntervalIntegrable (fun _ => B*b) volume 0 r := intervalIntegrable_const
    have h := (integral hZ hV hd hr).trans (intervalIntegral.integral_mono_on hr.1
      ((hV.norm.mono hh).intervalIntegrable_of_Icc hr.1) (hi.add hc)
        (fun _ hu => hv _ (hh hu)))
    rw [intervalIntegral.integral_add hi hc,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
    linarith only [norm_le_norm_sub_add (Z r) (Z 0),h₀,h,
      mul_le_mul_of_nonneg_left (scale_time hs hb hr) hB]
  refine (Calculus.continuous_gronwall hs.1.le (by positivity) (mul_nonneg hA hb.1)
    hZ.norm (fun _ _ => norm_nonneg _) he t ht).trans ?_
  rw [sub_zero,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (scale_time hs hb ht) hA).trans_eq (mul_comm _ _)))
      (by positivity)

end Curvature.Exterior.Trajectory
