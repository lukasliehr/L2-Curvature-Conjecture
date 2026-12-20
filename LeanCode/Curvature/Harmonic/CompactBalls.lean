import Curvature.Harmonic.Paths
import Curvature.Harmonic.Chart

/-!
# Compact closed balls for a possibly disconnected manifold

`st:harmonic-b:compact-balls`. Use the extended length distance until the
component has been selected. Its subspace metric is finite and complete.
Approximate segments constructed upstairs stay in the same component.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)

def LengthComplete : Prop :=
  ∀ u : ℕ → M, (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    hg.edist (u m) (u n) < ENNReal.ofReal ε) → ∃ x : M, Tendsto u atTop (𝓝 x)

variable [T2Space M]

theorem length_complete (h : hg.LengthComplete) :
    letI : EMetricSpace M := hg.emetric
    CompleteSpace M := by
  letI : EMetricSpace M := hg.emetric
  exact EMetric.complete_of_cauchySeq_tendsto fun u hu =>
    h u fun ε hε => EMetric.cauchySeq_iff.mp hu _ (ENNReal.ofReal_pos.mpr hε)

theorem component_finite (p : M) (x y : connectedComponent p) :
    hg.edist x y ≠ ⊤ := by
  have hx := (hg.edist_lt_top_iff p x).mpr x.property
  have hy := (hg.edist_lt_top_iff p y).mpr y.property
  rw [hg.edist_comm] at hx
  exact ((hg.edist_triangle x p y).trans_lt (ENNReal.add_lt_top.mpr ⟨hx,hy⟩)).ne

abbrev componentMetric (p : M) : MetricSpace (connectedComponent p) :=
  letI : EMetricSpace M := hg.emetric
  EMetricSpace.toMetricSpace (α := connectedComponent p) (hg.component_finite p)

theorem component_approximate (p : M) :
    letI := hg.componentMetric p
    HasApproximateSegments (connectedComponent p) := by
  letI : EMetricSpace M := hg.emetric
  letI := hg.componentMetric p
  intro x y r ε h₀ hr hε
  have he : hg.edist x y < ENNReal.ofReal (Dist.dist x y + ε) := by
    change EDist.edist x y < _
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
    exact lt_add_of_pos_right _ hε
  obtain ⟨γ,hx,hy,hd,hs⟩ := hg.exists_smooth_lt he
  have hm (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ connectedComponent p := by
    have hc := (isPreconnected_Icc.image γ hd.continuousOn).subset_connectedComponent
      (show x.val ∈ γ '' Icc 0 1 from ⟨0,left_mem_Icc.mpr zero_le_one,hx⟩)
    rw [connectedComponent_eq x.property]
    exact hc ⟨t,ht,rfl⟩
  have hu : ContinuousOn (fun t => (hg.edist x (γ t)).toReal) (Icc 0 1) :=
    ENNReal.continuousOn_toReal.comp
      (continuous_edist.comp_continuousOn (continuousOn_const.prodMk hd.continuousOn))
      (fun t ht => hg.component_finite p x ⟨γ t,hm t ht⟩)
  have hi : r ∈ Icc (hg.edist x (γ 0)).toReal (hg.edist x (γ 1)).toReal := by
    rw [hx,hy]
    exact ⟨by change (EDist.edist x x).toReal ≤ r; simpa using h₀,hr⟩
  obtain ⟨t,ht,htr⟩ := intermediate_value_Icc zero_le_one hu hi
  let z : connectedComponent p := ⟨γ t,hm t ht⟩
  change Dist.dist x z = r at htr
  refine ⟨z,htr.le,?_⟩
  have h₁ := hg.edist_le_elength ht.1 (hd.mono (Icc_subset_Icc le_rfl ht.2))
  have h₂ := hg.edist_le_elength ht.2 (hd.mono (Icc_subset_Icc ht.1 le_rfl))
  rw [hx] at h₁
  rw [hy] at h₂
  have hsum : EDist.edist x z + EDist.edist z y < ENNReal.ofReal (Dist.dist x y + ε) :=
    (add_le_add h₁ h₂).trans_lt ((hg.elength_add γ ht.1 ht.2).trans_lt hs)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg dist_nonneg dist_nonneg)] at hsum
  linarith

theorem compact_length_ball (h : hg.LengthComplete) (p : M) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact {x | hg.edist p x ≤ ENNReal.ofReal r} := by
  letI : EMetricSpace M := hg.emetric
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  letI : CompleteSpace M := hg.length_complete h
  letI : IsClosed (connectedComponent p) := isClosed_connectedComponent
  letI : LocallyCompactSpace (connectedComponent p) := isClosed_connectedComponent.locallyCompactSpace
  have hc : CompleteSpace (connectedComponent p) := IsClosed.completeSpace_coe
  letI := hg.componentMetric p
  letI : CompleteSpace (connectedComponent p) := hc
  letI := (hg.component_approximate p).proper
  let x : connectedComponent p := ⟨p,mem_connectedComponent⟩
  have he : {y | hg.edist p y ≤ ENNReal.ofReal r} =
      Subtype.val '' Metric.closedBall x r := by
    ext y
    constructor
    · intro hy
      have hm := (hg.edist_lt_top_iff p y).mp
        (lt_of_le_of_lt (show hg.edist p y ≤ ENNReal.ofReal r from hy) ENNReal.ofReal_lt_top)
      refine ⟨⟨y,hm⟩,Metric.mem_closedBall'.mpr ?_,rfl⟩
      change EDist.edist x (⟨y,hm⟩ : connectedComponent p) ≤ ENNReal.ofReal r at hy
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hr] at hy
    · rintro ⟨y,hy,rfl⟩
      change EDist.edist x y ≤ ENNReal.ofReal r
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall'.mp hy)
  rw [he]
  exact (isCompact_closedBall _ _).image continuous_subtype_val

end Curvature.IsRiemannian
