import Curvature.Extension.Classical.Boundary.Assembly.Bounds
import Curvature.Extension.Classical.Boundary.Assembly.Existence

/-!
# Translation of the selected fields across the unit sphere

Proposition 42.9, `st:classical-extension:smooth`. The bound family is
chosen before the input datum. A member of `Fields` records the smooth
representatives, the source and all the derivatives counted by `pathSum`.
The type is a subsingleton, so the representative is independent of every
choice in the existence argument.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Residual Low Weighted
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 350000

variable {c : Choices} {K : ℝ} {M : ℕ → ℝ} {s : Param → Correction}

theorem smooth (h : Estimates c K M) (b : Branch c K M s) {ε CP : ℝ}
    {L : ℕ → ℝ → ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (hp : 0 < CP)
    (hfree : ∀ d : Data, unweightedNorm (B 1) 2 d.perturbation ≤ ENNReal.ofReal ε →
      FreeBounds c d CP L) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ d : Data,
      d.δ ≤ ENNReal.ofReal (smallness ε CP (threshold τ K M)) →
      Nonempty (Fields c d s) ∧ ∀ m, pathSum c d s m ≤ C m * (d.D m).toReal := by
  obtain ⟨C,hC,hb⟩ := pathSum_bound h b
  refine ⟨C,hC,fun d hd => ?_⟩
  have hh := (Low.seed_small he hp h.sizes.threshold_pos hfree hd).2.2
  have hd' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_ofReal (smallness_pos he hp h.sizes.threshold_pos).le] at hd'
  exact ⟨fields h b hh, hb d (hd'.trans ((min_le_left _ _).trans he₁)) hh⟩

theorem uniform_smooth (c : Choices) :
    ∃ (K : ℝ) (M : ℕ → ℝ) (s : Param → Correction) (ε CP : ℝ) (C : ℕ → ℝ),
      Estimates c K M ∧ Branch c K M s ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < CP ∧
      0 < smallness ε CP (threshold τ K M) ∧ (∀ m, 0 < C m) ∧ ∀ d : Data,
      d.δ ≤ ENNReal.ofReal (smallness ε CP (threshold τ K M)) →
      Nonempty (Fields c d s) ∧ ∀ m, pathSum c d s m ≤ C m * (d.D m).toReal := by
  obtain ⟨K,M,h⟩ := estimates_exist c
  obtain ⟨s,b⟩ := branch_exists h
  obtain ⟨ε,CP,L,he,he',hp,_,hf⟩ := free c
  obtain ⟨C,hC,hb⟩ := smooth h b he he' hp hf
  exact ⟨K,M,s,ε,CP,C,h,b,he,he',hp,smallness_pos he hp h.sizes.threshold_pos,hC,hb⟩

end Curvature.Extension.Classical.Boundary
