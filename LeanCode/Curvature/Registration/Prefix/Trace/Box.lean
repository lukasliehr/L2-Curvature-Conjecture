import Curvature.Registration.TiltedK.Transfer
import Curvature.SpatialCap.Setting.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From a slice bound to Lebesgue measure on the comparison box

For `jet:trace`, the time interval has length one. The second lemma
allows a genuinely mixed bound on the right, since the temporal
connection derivative need not be bounded uniformly in time.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Registration.JetTrace

open Harmonic (X)
open SpatialCap (times)

abbrev ballMeasure (r : ℝ) := volume.restrict (ball (0:X) r)
abbrev timeMeasure := volume.restrict times
abbrev boxMeasure (r : ℝ) := timeMeasure.prod (ballMeasure r)

theorem time_univ : timeMeasure univ = 1 := by
  rw [timeMeasure,Measure.restrict_apply_univ,times,Real.volume_Icc]
  norm_num

theorem section_power {r : ℝ} {f : ℝ × X → ℝ} (hf : AEStronglyMeasurable f (boxMeasure r))
    {n : ℕ} (hn : n ≠ 0) :
    eLpNorm f n (boxMeasure r) ^ n =
      ∫⁻ t, eLpNorm (fun x => f (t,x)) n (ballMeasure r) ^ n ∂timeMeasure := by
  rw [← TiltedK.enorm_moment f hn,lintegral_prod _ (hf.aemeasurable.enorm.pow_const n)]
  exact lintegral_congr fun t => TiltedK.enorm_moment (fun x => f (t,x)) hn

theorem uniform_slice {r : ℝ} {f : ℝ × X → ℝ} (hf : AEStronglyMeasurable f (boxMeasure r))
    {n : ℕ} (hn : n ≠ 0) {B : ℝ≥0∞}
    (h : ∀ t ∈ times, eLpNorm (fun x => f (t,x)) n (ballMeasure r) ≤ B) :
    eLpNorm f n (boxMeasure r) ≤ B := by
  apply (ENNReal.pow_le_pow_left_iff hn).mp
  rw [section_power hf hn]
  have hh : ∀ᵐ t ∂timeMeasure, eLpNorm (fun x => f (t,x)) n (ballMeasure r) ^ n ≤ B ^ n :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ ht => pow_le_pow_left₀ zero_le (h _ ht) _
  exact (lintegral_mono_ae hh).trans_eq (by rw [lintegral_const,time_univ,mul_one])

theorem mixed_two {r : ℝ} {f : ℝ × X → ℝ} (hf : AEStronglyMeasurable f (boxMeasure r))
    {g : ℝ → ℝ≥0∞} {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (h : ∀ t ∈ times, eLpNorm (fun x => f (t,x)) 2 (ballMeasure r) ≤ D * g t) :
    eLpNorm f 2 (boxMeasure r) ≤ D * eLpNorm g 2 timeMeasure := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  have he : eLpNorm g 2 timeMeasure ^ 2 = ∫⁻ t, g t ^ 2 ∂timeMeasure := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]
    simp only [enorm_eq_self,ENNReal.rpow_two]
  have hi := section_power hf (by decide : (2:ℕ) ≠ 0)
  norm_num only [Nat.cast_ofNat] at hi
  rw [hi,mul_pow,he]
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht =>
    pow_le_pow_left₀ zero_le (h t ht) 2)).trans ?_
  simp only [mul_pow]
  exact (lintegral_const_mul' _ _ (by finiteness)).le

end Curvature.Registration.JetTrace
