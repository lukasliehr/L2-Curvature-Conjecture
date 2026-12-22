import Curvature.Optical.Massive.Correction.Increment.Lists
import Curvature.Optical.ParallelFrame.RaySup.Basic
import Curvature.Optical.Lapse.Interval

/-!
# Integrating the fixed-input variation in L²

Use the scalar interval bound on each spatial fibre followed by
Cauchy–Schwarz and Tonelli on the subinterval. This needs only
measurability of the spatial jets and avoids differentiating their
equivalence classes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction.Increment

open Sharp (X)
open CutTrace (Base)
open RaySup (sq_norm)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {s a b B : ℝ} {F G : Base → W}

theorem interval (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hB : 0 ≤ B)
    (hg : AEStronglyMeasurable G ((volume.restrict (Icc a b)).prod volume))
    (hc : ∀ x, ContinuousOn (fun t => G (t,x)) (Icc 0 s))
    (hd : ∀ x, ∀ t ∈ Icc 0 s, HasDerivWithinAt (fun r => F (r,x)) (G (t,x)) (Icc 0 s) t)
    (hn : ∀ t ∈ Icc a b, eLpNorm (fun x => G (t,x)) 2 volume ≤ ENNReal.ofReal B) :
    eLpNorm (fun x => F (b,x)-F (a,x)) 2 volume ≤ ENNReal.ofReal (B*(b-a)) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hm : μ univ = ENNReal.ofReal (b-a) := by
    rw [show μ = _ from rfl, Measure.restrict_apply_univ, Real.volume_Icc]
  have hp (x : X) : ‖F (b,x)-F (a,x)‖ₑ ^ 2 ≤
      (∫⁻ t, ‖G (t,x)‖ₑ ^ 2 ∂μ) * μ univ := by
    have hu : ContinuousOn (fun r => F (r,x)) (Icc 0 s) :=
      fun r hr => (hd x r hr).continuousWithinAt
    have he := (Lapse.interval_ftc hu (hc x)
      (fun r hr => (hd x r (Ioo_subset_Icc_self hr)).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)) ha hab hb).2
    have hj : AEStronglyMeasurable (fun t => G (t,x)) μ :=
      ((hc x).mono (Icc_subset_Icc ha hb)).aestronglyMeasurable measurableSet_Icc
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2) hj
    rw [eLpNorm_one_eq_lintegral_enorm, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      show (1:ℝ)/1 - 1/2 = 1/2 by norm_num] at h
    rw [he]
    refine (pow_le_pow_left' ((enorm_integral_le_lintegral_enorm _).trans h) 2).trans_eq ?_
    rw [mul_pow,sq_norm,← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  apply (ENNReal.pow_le_pow_left_iff (two_ne_zero : (2:ℕ) ≠ 0)).mp
  rw [sq_norm, ENNReal.ofReal_mul hB, mul_pow, ← hm]
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_mul_const' _ _ (measure_ne_top μ univ),
    ← lintegral_prod_symm (fun z : Base => ‖G z‖ₑ ^ 2) (hg.enorm.pow_const (2:ℕ)),
    lintegral_prod _ (hg.enorm.pow_const (2:ℕ)), sq (μ univ), ← mul_assoc]
  apply mul_le_mul_left
  rw [← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (sq_norm volume (fun x => G (t,x))).symm.trans_le (pow_le_pow_left' (hn t ht) 2)

end Curvature.Optical.Massive.Correction.Increment
