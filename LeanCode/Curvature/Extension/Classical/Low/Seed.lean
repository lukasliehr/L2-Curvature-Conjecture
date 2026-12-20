import Curvature.Extension.Classical.Free
import Curvature.Extension.Classical.Representatives
import Curvature.Extension.Selection.Sizes

/-! # The common threshold for the selected seed

`st:classical-extension:low-properties`. In particular, no division by
the size of the data is used.
-/

open Filter Metric Set
open scoped ENNReal
noncomputable section

namespace Curvature.Extension.Classical.Low

variable {c : Choices} {ε CP ε₀ : ℝ} {C : ℕ → ℝ → ℝ}

def smallness (ε CP ε₀ : ℝ) := min ε (ε₀ / CP)

theorem smallness_pos (he : 0 < ε) (hp : 0 < CP) (he₀ : 0 < ε₀) :
    0 < smallness ε CP ε₀ := lt_min he (div_pos he₀ hp)

theorem seed_small (he : 0 < ε) (hp : 0 < CP) (he₀ : 0 < ε₀)
    (hfree : ∀ d : Data, Weighted.unweightedNorm (B 1) 2 d.perturbation ≤ ENNReal.ofReal ε →
      FreeBounds c d CP C) {d : Data} (hd : d.δ ≤ ENNReal.ofReal (smallness ε CP ε₀)) :
    FreeBounds c d CP C ∧ ‖d.seedClass c‖ ≤ CP * d.δ.toReal ∧
    d.seedClass c ∈ closedBall 0 ε₀ := by
  have h₀ : Weighted.unweightedNorm (B 1) 2 d.perturbation ≤ d.δ :=
    le_add_right le_rfl
  have hf := hfree d (h₀.trans (hd.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
  have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top d.δ_finite.ne) hf.seed
  erw [← d.norm_seedClass c, ENNReal.toReal_ofReal (norm_nonneg (d.seedClass c)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le] at h₁
  refine ⟨hf, h₁, ?_⟩
  have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  rw [ENNReal.toReal_ofReal (smallness_pos he hp he₀).le] at hs
  rw [mem_closedBall, dist_zero_right]
  exact h₁.trans (by rw [mul_comm]; exact (le_div_iff₀ hp).mp (hs.trans (min_le_right _ _)))

end Curvature.Extension.Classical.Low
