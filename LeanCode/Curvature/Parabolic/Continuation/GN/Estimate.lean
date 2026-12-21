import Curvature.Parabolic.Continuation.GN.Holder
import Curvature.Parabolic.Continuation.GN.Integral

/-!
# From a pointwise flux estimate to the adjacent Lᵖ inequality

The two products with the bounded power are integrable before the
cutoffs are removed. A second application of Hölder after removing
the cutoffs gives the three precise exponents in Lemma 21.2.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Parabolic.Continuation.GN
open Graph (Plane)
open Sobolev (axis)

variable {u v w : Plane → ℝ} {a b : ℝ≥0∞} {p : ℝ} {Y : Fin 2 → Plane → ℝ}

theorem flux_integral (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hw : MemLp w 2 volume) (hw' : MemLp w (ENNReal.ofReal p) volume)
    (hc : Continuous w) (hn : ∀ x, 0 ≤ w x) {C : ℝ} (hb : ∀ x, w x ≤ C)
    (hp : 2 < p) (hY : ∀ i, ContDiff ℝ 1 (Y i))
    (h₁ : ∀ i x, |Y i x| ≤ u x * w x ^ (p-1))
    (h₂ : ∀ x, |(∑ i, fderiv ℝ (Y i) x (axis i)) - w x ^ p| ≤
      Real.sqrt 2 * (p-1) * (u x * v x * w x ^ (p-2))) :
    lpNorm w (ENNReal.ofReal p) volume ^ p ≤ Real.sqrt 2 * (p-1) *
      (∫ x, u x * v x * w x ^ (p-2)) := by
  let D (x : Plane) := ∑ i, fderiv ℝ (Y i) x (axis i)
  have hD : Continuous D := continuous_finsetSum _ fun i _ =>
    ((hY i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi (i) : Integrable (Y i) volume := by
    refine (integrable_product hu hw hc hn hb (sub_nonneg.mpr hp.le)).mono'
      (hY i).continuous.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,mul_assoc,mul_comm (w x),← Real.rpow_add_one' (hn x) (by linarith),
      show p-2+1 = p-1 by ring]
    exact h₁ i x
  have hp' : 0 < p := by linarith
  have ht : Integrable (fun x => w x ^ p) volume := by
    have h := hw'.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp'.le] at h
    exact h.congr (.of_forall fun x => by simp only [Real.norm_of_nonneg (hn _)])
  have hg := (integrable_product hu hv hc hn hb (sub_nonneg.mpr hp.le)).const_mul
    (Real.sqrt 2 * (p-1))
  have hr : Integrable (fun x => D x - w x ^ p) volume :=
    hg.mono' (hD.aestronglyMeasurable.sub ht.1) (.of_forall h₂)
  have hd : Integrable D volume :=
    (hr.add ht).congr (.of_forall fun x => sub_add_cancel _ _)
  have hz : (∫ x, D x) = 0 := integral_divergence hY hi hd
  have hl := integral_mono (ht.sub' hd) hg (fun x =>
    (le_abs_self (w x ^ p - D x)).trans ((abs_sub_comm ..).le.trans (h₂ x)))
  rw [integral_sub ht hd,hz,sub_zero,integral_const_mul] at hl
  rwa [lpNorm_rpow_eq hw' hn hp']

theorem adjacent_norm (hu : MemLp u a volume) (hv : MemLp v b volume)
    (hw : MemLp w (ENNReal.ofReal p) volume) (hn : ∀ x, 0 ≤ w x) (hp : 2 < p)
    (he : a⁻¹ + b⁻¹ + (ENNReal.ofReal p / ENNReal.ofReal (p-2))⁻¹ = (1:ℝ≥0∞)⁻¹)
    (hi : lpNorm w (ENNReal.ofReal p) volume ^ p ≤ Real.sqrt 2 * (p-1) *
      (∫ x, u x * v x * w x ^ (p-2))) :
    lpNorm w (ENNReal.ofReal p) volume ^ 2 ≤
      Real.sqrt 2 * (p-1) * lpNorm u a volume * lpNorm v b volume := by
  have h : 0 ≤ Real.sqrt 2 * (p-1) := mul_nonneg (by positivity) (by linarith)
  have hh := hi.trans (mul_le_mul_of_nonneg_left (holder_three hu hv hw hn hp he) h)
  rcases (lpNorm_nonneg (f := w) (p := ENNReal.ofReal p) (μ := volume)).eq_or_lt with hz | hz
  · rw [← hz,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg h lpNorm_nonneg) lpNorm_nonneg
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz (p-2))
  rw [← Real.rpow_two,← Real.rpow_add hz,show 2+(p-2) = p by ring]
  exact hh.trans_eq (by ring)

end Curvature.Parabolic.Continuation.GN
