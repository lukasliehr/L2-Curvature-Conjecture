import Curvature.Sharp.SquareSum.Partition

/-!
# Comparing dyadic and Fourier weights

Lemma 23.7. Reversing the ratio for negative smoothness orders
gives the same constants for both signs.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

variable {a b C : ℝ} {N j : ℕ} {ξ : X}

theorem power_ratio (ha : 0 < a) (hb : 0 < b)
    (hu : a ≤ C*b) (hl : b ≤ C*a) (s : ℝ) :
    a ^ s ≤ C ^ |s| * b ^ s := by
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hb _),← Real.div_rpow ha.le hb.le]
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hb).mpr hu) hs
  · rw [abs_of_nonpos hs,show (a/b) ^ s = (b/a) ^ (-s) by
      rw [← inv_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]]
    exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ ha).mpr hl) (neg_nonneg.mpr hs)

theorem core_power (h : ξ ∈ band 1 j) (s : ℝ) :
    scale j ^ s ≤ (14:ℝ) ^ |s| * weight ξ ^ s ∧
    weight ξ ^ s ≤ (14:ℝ) ^ |s| * scale j ^ s := by
  obtain ⟨hl,hu⟩ := weight_core h
  have hh : scale j ≤ 14 * weight ξ := hl.trans
    (le_mul_of_one_le_left (weight_pos ξ).le (by norm_num))
  exact ⟨power_ratio (scale_pos j) (weight_pos ξ) hh hu s,
    power_ratio (weight_pos ξ) (scale_pos j) hu hh s⟩

theorem band_power (h : ξ ∈ band (N+1) j) (s : ℝ) :
    scale j ^ s ≤ (2:ℝ) ^ (((N:ℝ)+4)*|s|) * weight ξ ^ s ∧
    weight ξ ^ s ≤ (2:ℝ) ^ (((N:ℝ)+4)*|s|) * scale j ^ s := by
  have hl := (weight_scale h).1.trans (mul_le_mul_of_nonneg_right
    (scale_mono (Nat.le_add_right N 4)) (weight_pos ξ).le)
  have hu := (weight_band h).2
  rw [show (2:ℝ) ^ (((N:ℝ)+4)*|s|) = scale (N+4) ^ |s| by
    rw [Real.rpow_mul (by norm_num),scale]; norm_cast]
  exact ⟨power_ratio (scale_pos j) (weight_pos ξ) hl hu s,
    power_ratio (weight_pos ξ) (scale_pos j) hu hl s⟩

theorem core_sq_power (h : ξ ∈ band 1 j) (s : ℝ) :
    (14:ℝ) ^ (-2*|s|) * weight ξ ^ (2*s) ≤ scale j ^ (2*s) ∧
    scale j ^ (2*s) ≤ (14:ℝ) ^ (2*|s|) * weight ξ ^ (2*s) := by
  have hh := core_power h (2*s)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  rw [neg_mul,Real.rpow_neg (by norm_num),inv_mul_le_iff₀ (by positivity)]
  exact ⟨hh.2,hh.1⟩

end Curvature.Sharp
