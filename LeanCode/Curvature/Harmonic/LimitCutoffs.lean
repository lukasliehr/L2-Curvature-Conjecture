import Curvature.Harmonic.LimitCutoffs.Local
import Curvature.Harmonic.LimitCutoffs.Patches

/-!
# Convergence of zero-extended chart cutoffs

Part 3, `st:fd019-2:cutoffs`. A smooth structure on the realized metric
space supplies smooth inverse chart maps. We use both their actual
domains and the ordinary metric on this space. The mixed convergence
of local transitions is needed only inside the limiting overlap.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.Realization

open Approximation LimitCutoffs
local notation "I" => 𝓘(ℝ, X)
universe u v w

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v} {S : Samples hg p r₀ ε A}
    {a b : A} {φ : X → ℝ} {Y : Type w} [MetricSpace Y] [ChartedSpace X Y]
    (R : Realization S Y) {χ : A → OpenPartialHomeomorph X Y}

theorem cutoffs_mixed (hχ : ∀ a, (χ a).source = ball 0 (2*(r₀/10)))
    (ha : ∀ a, EqOn (R.F a) (χ a) (ball 0 (2*(r₀/10))))
    (hc : ∀ a, (χ a).symm ∈ maximalAtlas I ∞ Y) (ht : Transitions S χ a b)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 (r₀/10))
    {O : Set X} (hO : closure O ⊆ ball 0 (2*(r₀/10))) :
    Mixed O (pullback S a b φ) (extend (χ b).symm (r₀/10) φ ∘ χ a) := by
  have hK := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (hO.trans ball_subset_closedBall)
  apply Mixed.of_local hK
  intro z hz
  have hza := (hχ a).symm.subset (hO hz)
  by_cases h : χ a z ∈ (χ b) '' tsupport φ
  · obtain ⟨y,hy,he⟩ := h
    have hy' : y ∈ (χ b).source := (hχ b).symm.subset
      (ball_subset_ball (by linarith [S.positive]) (hs hy))
    have hz' : χ a z ∈ (χ b).target := he ▸ (χ b).map_source hy'
    exact on_overlap hc ht hφ hs ⟨hza,hz'⟩
  · exact off_support hχ ha hk hs hza h

/-- Smoothness for every defining index, and convergence for every
relatively compact open subdomain. The original chart source may be
larger than the parameter ball used in the test. -/
theorem cutoffs [IsManifold I ∞ Y] (hχ : ∀ a, (χ a).source = ball 0 (2*(r₀/10)))
    (ha : ∀ a, EqOn (R.F a) (χ a) (ball 0 (2*(r₀/10))))
    (hc : ∀ a, (χ a).symm ∈ maximalAtlas I ∞ Y) (ht : Transitions S χ a b)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 (r₀/10)) :
    (∀ j (h : S.labels.start b ≤ j),
      ContMDiff I 𝓘(ℝ,ℝ) ∞ (extend (S.chart b j h) (r₀/10) φ)) ∧
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (extend (χ b).symm (r₀/10) φ) ∧
    ∀ O : Set X, IsOpen O → closure O ⊆ ball 0 (2*(r₀/10)) →
      Mixed O (pullback S a b φ) (extend (χ b).symm (r₀/10) φ ∘ χ a) := by
  have ht' : ball 0 (r₀/10) ⊆ (χ b).source := by
    rw [hχ b]
    exact ball_subset_ball (by linarith [S.positive])
  exact ⟨fun j h => extend_contMDiff (S.harmonic b j h).atlas (test_target b j h) hφ hk hs,
    extend_contMDiff (hc b) ht' hφ hk hs, fun _ _ hO => R.cutoffs_mixed hχ ha hc ht hφ hk hs hO⟩

end Curvature.Harmonic.Realization
