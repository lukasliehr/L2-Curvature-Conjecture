import Curvature.Harmonic.Realization.Prelimit

/-!
# Finite covers in the sample manifolds

In `st:fd019-2:open-cover`, the level indexed by n has covering
radius n+1. The mesh leaves enough room to use the open coordinate
ball of radius s/4 for every point of the pointed ball.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.Samples

universe u v
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v} (S : Samples hg p r₀ ε A)

theorem cover_small (n j : ℕ) (hj : S.labels.threshold n ≤ j)
    {z : M j} (hz : z ∈ (hg j).spatialBall (p j) (n+1)) :
    ∃ a, ∃ ha : a ∈ S.labels.level n,
      z ∈ (S.chart a j ((S.labels.start_le ha).trans hj)).symm '' ball 0 ((r₀/10)/4) := by
  obtain ⟨a,ha,hd⟩ := S.cover n j hj z hz
  have hr := S.positive
  have hs : mesh r₀ ε ≤ (r₀/10)/4 / Real.sqrt (Real.exp ε) := by
    refine (min_le_right _ _).trans ?_
    rw [div_div (r₀/10) 4]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [Real.sqrt_pos.mpr (Real.exp_pos ε)])
  have h := S.margin a j ((S.labels.start_le ha).trans hj) (y := 0)
    (mem_ball_self (by positivity)) (σ := (r₀/10)/4) (by rw [norm_zero]; linarith)
  rw [S.symm_zero] at h
  refine ⟨a,ha,h ?_⟩
  change (hg j).edist _ z < _
  rw [(hg j).edist_comm]
  exact hd.trans_le (ENNReal.ofReal_le_ofReal hs)

theorem prelimit_cover {R : ℝ} (n j : ℕ) (hR : R < n+1) (hj : S.labels.threshold n ≤ j) :
    closedBall (hg j) (p j) R ⊆ ⋃ a, ⋃ ha : a ∈ S.labels.level n,
      (S.chart a j ((S.labels.start_le ha).trans hj)).symm '' ball 0 ((r₀/10)/4) := by
  intro z hz
  obtain ⟨a,ha,he⟩ := S.cover_small n j hj (z := z)
    (hz.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz.1).mpr hR))
  exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,he⟩⟩

end Curvature.Harmonic.Samples
