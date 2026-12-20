import Curvature.Geometry.Distance.Paths
import Curvature.Geometry.Distance.Proper

/-!
# Riemannian distance on a connected component

Proposition 10.14, `st:geometry:riemannian-distance`. The open component
can carry its own metric on the restricted atlas. Distances from one
endpoint vary continuously along a nearly minimizing path, so the path
can be cut at a prescribed intermediate distance. This supplies the
approximate segments used in the compact-ball argument.
-/

noncomputable section

open Set Manifold Filter TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology

namespace Curvature

section Component

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

include E in
/-- Openness is independent of the metric, which may be given only on the
chosen component. The model includes the zero-dimensional case. -/
theorem charted_component_open (x : M) : IsOpen (connectedComponent x) := by
  letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  exact isOpen_connectedComponent

/-- This open submanifold inherits the restricted atlas. -/
def componentDomain (x : M) : Opens M := ⟨connectedComponent x, charted_component_open E x⟩

instance componentDomain_connected (x : M) : ConnectedSpace (componentDomain E x) :=
  isConnected_iff_connectedSpace.mp isConnected_connectedComponent

theorem componentDomain_smooth [IsManifold 𝓘(ℝ, E) ∞ M] (x : M) :
    IsManifold 𝓘(ℝ, E) ∞ (componentDomain E x) := by infer_instance

end Component

namespace IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [PreconnectedSpace M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)

/-- The metric topology agrees by construction with the original atlas topology. -/
theorem metric_topology :
    hg.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace M) := rfl

theorem dist_zero_iff (x y : M) : hg.dist x y = 0 ↔ x = y := by
  letI : MetricSpace M := hg.metric
  exact dist_eq_zero (x := x) (y := y)

theorem dist_symm (x y : M) : hg.dist x y = hg.dist y x := by
  letI : MetricSpace M := hg.metric
  exact dist_comm x y

theorem dist_triangle_le (x y z : M) :
    hg.dist x z ≤ hg.dist x y + hg.dist y z := by
  letI : MetricSpace M := hg.metric
  exact dist_triangle x y z

theorem dist_lipschitz (x y z : M) : |hg.dist x y - hg.dist x z| ≤ hg.dist y z := by
  letI : MetricSpace M := hg.metric
  rw [hg.dist_symm x y, hg.dist_symm x z]
  exact abs_dist_sub_le y z x

/-- A nearly minimizing path cut where its distance from the starting
point reaches the prescribed radius gives an approximate segment.
Any such cut suffices, so no shortest-path assumption is needed. -/
theorem approximate_segments :
    letI : MetricSpace M := hg.metric
    HasApproximateSegments M := by
  letI : MetricSpace M := hg.metric
  intro x y r ε h0 hr hε
  change r ≤ hg.dist x y at hr
  have he : hg.edist x y < ENNReal.ofReal (hg.dist x y + ε) := by
    rw [← hg.ofReal_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (h0.trans hr)]
    exact lt_add_of_pos_right _ hε
  obtain ⟨γ, hx, hy, hd, he'⟩ := hg.exists_smooth_lt he
  have hc : ContinuousOn (fun t ↦ hg.dist x (γ t)) (Icc 0 1) :=
    (hg.lipschitz_dist x).continuous.comp_continuousOn hd.continuousOn
  have hmem : r ∈ Icc (hg.dist x (γ 0)) (hg.dist x (γ 1)) := by
    rw [hx, hy, (hg.dist_zero_iff x x).mpr rfl]
    exact ⟨h0, hr⟩
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le_one hc hmem
  change hg.dist x (γ t) = r at htr
  refine ⟨γ t, htr.le, ?_⟩
  have h₁ := hg.edist_le_elength ht.1 (hd.mono (Icc_subset_Icc le_rfl ht.2))
  have h₂ := hg.edist_le_elength ht.2 (hd.mono (Icc_subset_Icc ht.1 le_rfl))
  rw [hx] at h₁
  rw [hy] at h₂
  have hs := (add_le_add h₁ h₂).trans_lt ((hg.elength_add γ ht.1 ht.2).trans_lt he')
  have hs' : hg.dist x (γ t) + hg.dist (γ t) y < hg.dist x y + ε := by
    have hp : 0 ≤ hg.dist x (γ t) := ENNReal.toReal_nonneg
    have hq : 0 ≤ hg.dist (γ t) y := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg hp hq),
      ENNReal.ofReal_add hp hq,
      hg.ofReal_dist, hg.ofReal_dist]
    exact hs
  change hg.dist (γ t) y < hg.dist x y - r + ε
  linarith

/-- Sequential completeness with respect to the actual metric, expressed
without any auxiliary metric or uniform structure on the manifold. -/
def SequentiallyComplete : Prop :=
  ∀ u : ℕ → M, (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, hg.dist (u m) (u n) < ε) →
    ∃ x : M, Tendsto u atTop (𝓝 x)

theorem proper_of_complete (h : hg.SequentiallyComplete) :
    letI : MetricSpace M := hg.metric
    ProperSpace M := by
  letI : MetricSpace M := hg.metric
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  letI : CompleteSpace M := Metric.complete_of_cauchySeq_tendsto
    (fun u hu ↦ h u (Metric.cauchySeq_iff.mp hu))
  exact HasApproximateSegments.proper hg.approximate_segments

/-- Every closed ball in the original manifold topology is compact under
the completeness hypothesis of Proposition 10.14. -/
theorem compact_closedBall (h : hg.SequentiallyComplete) (x : M) (r : ℝ) :
    IsCompact {y | hg.dist x y ≤ r} := by
  letI : MetricSpace M := hg.metric
  letI : ProperSpace M := hg.proper_of_complete h
  have he : {y | hg.dist x y ≤ r} = Metric.closedBall x r :=
    Set.ext fun y ↦ by rw [Metric.mem_closedBall']; exact Iff.rfl
  rw [he]
  exact isCompact_closedBall _ _

end IsRiemannian
end Curvature
