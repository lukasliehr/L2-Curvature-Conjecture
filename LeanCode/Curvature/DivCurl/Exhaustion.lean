import Curvature.DivCurl.Differential

/-!
# Compactly supported cutoff sequences

Definition 135.5, `def:divcurl:exhaustion` (part20.tex, lines 2519–2533).
The error is the supremum of the metric length of the actual differential.
It is finite by compact support. On an empty manifold it is zero.
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)

theorem bddAbove_differentialNorm {χ : M → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 χ) (hc : HasCompactSupport χ) :
    BddAbove (range (hg.differentialNorm χ)) :=
  (hg.continuous_differentialNorm hχ).bddAbove_range_of_hasCompactSupport
    (hg.differentialNorm_compactSupport hc)

structure CutoffSequence where
  χ : ℕ → M → ℝ
  regular : ∀ m, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 (χ m)
  compact : ∀ m, HasCompactSupport (χ m)
  bounds : ∀ m x, χ m x ∈ Icc (0 : ℝ) 1
  limit : ∀ x, Tendsto (fun m => χ m x) atTop (𝓝 1)
  decay : Tendsto (fun m => ⨆ x, hg.differentialNorm (χ m) x) atTop (𝓝 0)

namespace CutoffSequence

variable {hg} (c : hg.CutoffSequence)

/-- The supremum on the whole manifold, in the real numbers. -/
def ε (m : ℕ) : ℝ := ⨆ x, hg.differentialNorm (c.χ m) x

theorem ε_nonneg (m : ℕ) : 0 ≤ c.ε m :=
  Real.iSup_nonneg (hg.differentialNorm_nonneg _)

theorem ε_empty [IsEmpty M] (m : ℕ) : c.ε m = 0 := by
  exact Real.iSup_of_isEmpty _

theorem differential_le (m : ℕ) (x : M) : hg.differentialNorm (c.χ m) x ≤ c.ε m :=
  le_ciSup (hg.bddAbove_differentialNorm (c.regular m) (c.compact m)) x

theorem abs_differential_le (m : ℕ) (x : M) : |hg.differentialNorm (c.χ m) x| ≤ c.ε m := by
  rw [abs_of_nonneg (hg.differentialNorm_nonneg _ _)]
  exact c.differential_le m x

theorem tendsto_ε : Tendsto c.ε atTop (𝓝 0) := c.decay

end CutoffSequence
end Curvature.IsRiemannian
