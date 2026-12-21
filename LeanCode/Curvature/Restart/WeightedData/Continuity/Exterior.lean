import Curvature.Restart.WeightedData.Continuity.Multiplier
import Curvature.Restart.WeightedData.Comparison

/-!
# Comparing annular energies and exterior square masses

Use the plateau of the compact multiplier for the lower bound,
and the inner cutoff support and range for the upper bound.
The upper comparison also applies when the untruncated norm is
infinite.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

variable {R Λ L P : ℝ} {g k : X → Mat}

theorem energy_eq (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    {m : X → ℝ} (hi : Integrable (density g k m) (vol (exterior R))) :
    ENNReal.ofReal (energy R g k m) =
      ∫⁻ x in (exterior R : Set X), ENNReal.ofReal (density g k m x) :=
  ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem (exterior R).isOpen.measurableSet).mono fun _ hx => density_nonneg hg k m hx)

theorem annulus_le (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (hR : 1 ≤ R) (hL : R+1 ≤ L) (hP : 2*L < P)
    (hi : Integrable (density g k (multiplier L P)) (vol (exterior R))) :
    (∫⁻ x in (exterior (2*L) : Set X) ∩ Metric.ball 0 P, ENNReal.ofReal (Wsq g k x)) ≤
      ENNReal.ofReal (Λ ^ 3) * ENNReal.ofReal (energy R g k (multiplier L P)) := by
  rw [energy_eq hg hi,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hs : (exterior (2*L) : Set X) ∩ Metric.ball 0 P ⊆ exterior R :=
    fun _ hx => (by linarith : R < 2*L).trans hx.1
  refine le_trans ?_ (lintegral_mono_set hs)
  refine setLIntegral_mono' ((exterior (2*L)).isOpen.measurableSet.inter measurableSet_ball)
    fun x hx => ?_
  have h := (energy_density_bounds hg k (multiplier L P) (hs hx)).1
  have hp := zero_lt_one.trans_le hg.lower
  rw [ζ_eq,mask_one (by linarith) (by linarith) (le_of_lt (show 2*L < ‖x‖ from hx.1))
    (mem_ball_zero_iff.mp hx.2).le,one_pow,one_mul,inv_pow,inv_mul_le_iff₀ (by positivity)] at h
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

theorem energy_le (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (hR : 1 ≤ R) (hL : R+1 ≤ L)
    (hi : Integrable (density g k (multiplier L P)) (vol (exterior R))) :
    ENNReal.ofReal (energy R g k (multiplier L P)) ≤
      ENNReal.ofReal (Λ ^ 3) * outer L (Wsq g k) := by
  rw [energy_eq hg hi,outer,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (exterior L).isOpen.measurableSet]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := (exterior R : Set X))) (le_refl _))
  refine setLIntegral_mono' (exterior R).isOpen.measurableSet fun x hx => ?_
  have h := (energy_density_bounds hg k (multiplier L P) hx).2
  have hp := zero_lt_one.trans_le hg.lower
  rw [ζ_eq] at h
  by_cases hu : x ∈ (exterior L : Set X)
  · rw [indicator_of_mem hu,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Wsq_nonneg _ _ _)
        (pow_le_one₀ (mask_range L P x).1 (mask_range L P x).2)) (by positivity)))
  · rw [indicator_of_notMem hu]
    rw [mask_zero (by linarith : 0 < L) P (not_lt.mp hu),zero_pow (by decide),zero_mul,mul_zero] at h
    exact ENNReal.ofReal_eq_zero.mpr h |>.le

end Curvature.Restart.Exterior.Continuity
