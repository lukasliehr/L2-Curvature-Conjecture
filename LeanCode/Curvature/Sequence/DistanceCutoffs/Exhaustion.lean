import Curvature.Harmonic.CompactBalls
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Compact distance cutoffs without a connectedness hypothesis

For `st:sequence:distance-cutoffs`, take the truncated extended distance
to successive compact sets of an exhaustion. A finite cover by unit balls
shows the support lies in a finite union of compact length balls. This
also treats the empty manifold and components missed by the compact set.
-/

open Filter Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.DistanceCutoffs

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}


variable [T2Space M] (hg : IsRiemannian 𝓘(ℝ,E) g)

theorem complete_of_components
    (hc : ∀ p : M, letI := hg.componentMetric p; CompleteSpace (connectedComponent p)) :
    hg.LengthComplete := by
  intro u hu
  obtain ⟨N,hN⟩ := hu 1 one_pos
  let p := u N
  letI := hg.componentMetric p
  letI : CompleteSpace (connectedComponent p) := hc p
  have hm (n : ℕ) : u (n+N) ∈ connectedComponent p :=
    (hg.edist_lt_top_iff _ _).mp ((hN _ le_rfl _ (Nat.le_add_left _ _)).trans_le le_top)
  let v : ℕ → connectedComponent p := fun n => ⟨u (n+N),hm n⟩
  have hv : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨k,hk⟩ := hu ε hε
    refine ⟨k,fun m hm n hn => ?_⟩
    have H := hk (m+N) (hm.trans (Nat.le_add_right _ _)) (n+N) (hn.trans (Nat.le_add_right _ _))
    exact (ENNReal.lt_ofReal_iff_toReal_lt (hg.component_finite p (v m) (v n))).mp H
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hv
  exact ⟨x,(tendsto_add_atTop_iff_nat N).mp (continuous_subtype_val.continuousAt.tendsto.comp hx)⟩

section Metric

variable {Y : Type*} [PseudoEMetricSpace Y]

private def truncated (R : ℝ) (K : Set Y) (x : Y) : ℝ≥0∞ :=
  min (infEDist x K) (ENNReal.ofReal R)

private theorem finite_truncated (R : ℝ) (K : Set Y) (x : Y) : truncated R K x ≠ ⊤ :=
  ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne

private theorem truncated_le (R : ℝ) (K : Set Y) {x y : Y} (h : edist x y ≠ ⊤) :
    (truncated R K x).toReal ≤ (truncated R K y).toReal + (edist x y).toReal := by
  rw [← ENNReal.toReal_add (finite_truncated R K y) h]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite_truncated R K y,h⟩)
  unfold truncated
  rcases le_total (infEDist y K) (ENNReal.ofReal R) with h₁|h₁
  · rw [min_eq_left h₁]
    exact (min_le_left _ _).trans infEDist_le_infEDist_add_edist
  · rw [min_eq_right h₁]
    exact (min_le_right _ _).trans le_self_add

end Metric

def distance (R : ℝ) (K : Set M) (x : M) : ℝ :=
  letI := hg.emetric
  1 - (truncated R K x).toReal / R

theorem distance_mem {R : ℝ} (hR : 0 < R) (K : Set M) (x : M) :
    distance hg R K x ∈ Icc (0:ℝ) 1 := by
  letI := hg.emetric
  have he : (truncated R K x).toReal ≤ R :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans_eq
      (ENNReal.toReal_ofReal hR.le)
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hR).mpr (by rwa [one_mul])),
    sub_le_self _ (div_nonneg ENNReal.toReal_nonneg hR.le)⟩

theorem distance_continuous (R : ℝ) (K : Set M) : Continuous (distance hg R K) := by
  letI := hg.emetric
  have hc : Continuous (truncated R K) := continuous_infEDist.min continuous_const
  have h := ENNReal.continuousOn_toReal.comp_continuous hc (fun x => finite_truncated R K x)
  exact continuous_const.sub (h.div_const _)

theorem distance_lipschitz {R : ℝ} (hR : 0 < R) (K : Set M) (x y : M)
    (hxy : hg.edist x y ≠ ⊤) :
    |distance hg R K x - distance hg R K y| ≤ (1/R) * (hg.edist x y).toReal := by
  letI := hg.emetric
  have h₁ := truncated_le R K (x := x) (y := y) hxy
  have h₂ := truncated_le R K (x := y) (y := x) (by rwa [edist_comm])
  rw [edist_comm] at h₂
  unfold distance
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hR,one_div,inv_mul_eq_div]
  rw [← hg.emetric_edist]
  exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩) hR.le

theorem distance_eq_one {R : ℝ} {K : Set M} {x : M} (hx : x ∈ K) :
    distance hg R K x = 1 := by
  letI := hg.emetric
  simp [distance,truncated,infEDist_zero_of_mem hx]

theorem distance_compact (hc : hg.LengthComplete) {R : ℝ} (hR : 0 < R) {K : Set M}
    (hk : IsCompact K) : HasCompactSupport (distance hg R K) := by
  letI := hg.emetric
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun p => {x | hg.edist p x < 1})
    (fun p => hg.isOpen_edist_lt p 1) (fun x _ => mem_iUnion.mpr
      ⟨x,show edist x x < 1 by simp⟩)
  have he : IsCompact (⋃ p ∈ (s : Set M), {x | hg.edist p x ≤ ENNReal.ofReal (1 + R)}) :=
    s.finite_toSet.isCompact_biUnion (fun p _ => hg.compact_length_ball hc p (by positivity))
  apply HasCompactSupport.of_support_subset_isCompact he
  intro x hx
  have ht : infEDist x K < ENNReal.ofReal R := by
    by_contra! h
    exact hx (by simp [distance,truncated,min_eq_right h,ENNReal.toReal_ofReal hR.le,hR.ne'])
  obtain ⟨y,hy,hxy⟩ := infEDist_lt_iff.mp ht
  obtain ⟨p,hp,hpy⟩ := mem_iUnion₂.mp (hs hy)
  refine mem_iUnion₂.mpr ⟨p,hp,?_⟩
  change edist p x ≤ ENNReal.ofReal (1 + R)
  rw [ENNReal.ofReal_add zero_le_one hR.le,ENNReal.ofReal_one]
  rw [edist_comm] at hxy
  exact (edist_triangle p y x).trans (add_le_add (show edist p y < 1 from hpy).le hxy.le)

end Curvature.Sequence.DistanceCutoffs
