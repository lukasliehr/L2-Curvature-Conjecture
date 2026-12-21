import Curvature.Harmonic.Exterior.Low.Bounds

/-!
# Unweighted first derivatives on an exterior domain

Capture both estimates of `st:fd019-4:weighted-low` with numerical
constant √2. The same proof applies to arbitrary open sets and gives
all restrictions of the two lower orders.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Weighted (MemWeighted MemSobolev LocalSobolev Region vol weightedNorm exterior ordered
  orderedAt ordered_weak ordered_weight_comparison weight weight_ge_one)
open LimitNotation (classicalArray)
open Extension.Ball.Density (D₁ D₂)
open RicciCoordinates (Mat)

variable {G J : X → Mat 3} {Ω V : Region} {q : ℕ}

theorem weighted_low_sq (hs : ContDiffOn ℝ ∞ G Ω) (hj : ContDiffOn ℝ ∞ J Ω) :
    hnorm Ω 1 (D₁ G) ^ 2 ≤ 2 * weightedNorm Ω 2 (-1/2) (G-1) ^ 2 ∧
    hnorm Ω 1 J ^ 2 ≤ weightedNorm Ω 1 (-3/2) J ^ 2 := by
  have h : ContDiffOn ℝ ∞ (G-1) Ω := hs.sub contDiffOn_const
  have H := low_gradient_sq h
  rw [Finish.D₁_sub_one] at H
  exact ⟨H,low_second_sq hj⟩

theorem weighted_low_restrict (hs : ContDiffOn ℝ ∞ G Ω) (hj : ContDiffOn ℝ ∞ J Ω)
    (hG : MemWeighted Ω 2 (-1/2) (G-1)) (hJ : MemWeighted Ω 1 (-3/2) J)
    (hV : V ≤ Ω) (hq : q ≤ 1) :
    MemSobolev V q (D₁ G) ∧ MemSobolev V q J ∧
    hnorm V q (D₁ G) + hnorm V q J ≤ ENNReal.ofReal (Real.sqrt 2) *
      (weightedNorm Ω 2 (-1/2) (G-1) + weightedNorm Ω 1 (-3/2) J) := by
  have h : ContDiffOn ℝ ∞ (G-1) Ω := hs.sub contDiffOn_const
  have H := low_gradient h
  rw [Finish.D₁_sub_one] at H
  have h₁ := (hnorm_mono (first_smooth hs) hV hq).trans H
  have h₂ := (hnorm_mono hj hV hq).trans (Weighted.le_of_sq_eNorm (low_second_sq hj))
  refine ⟨memSobolev_of_hnorm ((first_smooth hs).mono hV)
    (h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.2)),
    memSobolev_of_hnorm (hj.mono hV) (h₂.trans_lt hJ.2),?_⟩
  rw [mul_add]
  exact add_le_add h₁ (h₂.trans (le_mul_of_one_le_left zero_le
    (ENNReal.one_le_ofReal.mpr (Real.one_le_sqrt.mpr (by norm_num)))))

theorem weighted_low (hs : ContDiffOn ℝ ∞ G Ω) (hj : ContDiffOn ℝ ∞ J Ω)
    (hG : MemWeighted Ω 2 (-1/2) (G-1)) (hJ : MemWeighted Ω 1 (-3/2) J) :
    MemSobolev Ω 1 (D₁ G) ∧ MemSobolev Ω 1 J ∧
    hnorm Ω 1 (D₁ G) + hnorm Ω 1 J ≤ ENNReal.ofReal (Real.sqrt 2) *
      (weightedNorm Ω 2 (-1/2) (G-1) + weightedNorm Ω 1 (-3/2) J) :=
  weighted_low_restrict hs hj hG hJ le_rfl le_rfl

end Curvature.Harmonic.ExteriorChart
