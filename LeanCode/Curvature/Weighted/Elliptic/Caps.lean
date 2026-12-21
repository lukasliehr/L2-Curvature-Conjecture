import Curvature.Weighted.Elliptic.Geometry
import Curvature.Green.Comparison.Norm

/-!
# Compact caps for one Euclidean end

Lemma 16.36 (`st:fd016-2:caps`). An enlarged cap contains a
neighbourhood of the preceding one since the closed outer tail is
inside the closed support of the end partition member. The volume
estimate only sums unit core balls and one end ball.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic
open Green (endCore endTail)
local notation "I" => 𝓘(ℝ, X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace CoreAtlas
variable (A : CoreAtlas M) {s : ℝ}

theorem tail_closed (hs : 2 * A.R₀ < s) (i : Fin A.ne) :
    IsClosed ((A.ends i).source ∩ (A.ends i) ⁻¹' {x : X | s ≤ ‖x‖}) := by
  have he : (A.ends i).source ∩ (A.ends i) ⁻¹' {x : X | s ≤ ‖x‖} =
      tsupport (A.ζ (.inl i)) ∩ (A.ends i) ⁻¹' {x : X | s ≤ ‖x‖} := by
    refine Subset.antisymm ?_ (inter_subset_inter (A.end_support i) Subset.rfl)
    · rintro p ⟨hp,hx⟩
      exact ⟨subset_tsupport _ ((A.plateau i p ⟨hp,hs.trans_le hx⟩).trans_ne one_ne_zero),hx⟩
  rw [he]
  apply (IsClosed.inter_preimage_val_iff (isClosed_tsupport _)).mp
  exact (isClosed_le continuous_const continuous_norm).preimage
    ((A.ends i).continuousOn.mono (A.end_support i)).restrict

theorem cap_interior (hs : 4*A.R₀ ≤ s) :
    endCore A.ends s ⊆ interior (endCore A.ends (s+1)) := by
  let T (i : Fin A.ne) := (A.ends i).source ∩ (A.ends i) ⁻¹' {x : X | s+1 ≤ ‖x‖}
  have ht : IsClosed (⋃ i, T i) :=
    isClosed_iUnion_of_finite fun i => A.tail_closed (by linarith [A.radius]) i
  have hsub : (⋃ i, T i)ᶜ ⊆ endCore A.ends (s+1) := by
    intro p hp h
    obtain ⟨i,hi,hi'⟩ := mem_iUnion.mp h
    exact hp (mem_iUnion.mpr ⟨i,hi,le_of_lt (show s+1 < ‖A.ends i p‖ from hi')⟩)
  refine Subset.trans ?_ (interior_maximal hsub ht.isOpen_compl)
  intro p hp h
  obtain ⟨i,hi,hx⟩ := mem_iUnion.mp h
  exact hp (mem_iUnion.mpr ⟨i,hi,(lt_add_one s).trans_le hx⟩)

theorem interiors_cover (p : M) :
    ∃ s : ℝ, 4*A.R₀ ≤ s ∧ p ∈ interior (endCore A.ends s) := by
  obtain ⟨s,hs⟩ := (Set.finite_range (fun i => ‖A.ends i p‖)).bddAbove
  let r := max (4*A.R₀) s
  refine ⟨r+1,(le_max_left _ _).trans (lt_add_one r).le,A.cap_interior (le_max_left _ _) ?_⟩
  intro h
  obtain ⟨i,_,hx⟩ := mem_iUnion.mp h
  exact (not_lt.mpr ((hs (mem_range_self i)).trans (le_max_right _ _))) hx

end CoreAtlas

variable [MeasurableSpace M] [BorelSpace M]

omit [ConnectedSpace M] [T2Space M] in
theorem chart_volume_le {c : OpenPartialHomeomorph M X} {Λ : ℝ} {S : Set M}
    (hg : IsRiemannian I g) (hc : c ∈ maximalAtlas I ∞ M) (h : Green.Comparison g c S Λ)
    (hs : MeasurableSet S) :
    Harmonic.volumeMeasure hg S ≤ ENNReal.ofReal (Λ ^ (3/2:ℝ)) * volume (c '' S) := by
  have he := congrArg (fun μ : Measure M => μ univ) (h.map_subset hg hc)
  rw [Measure.restrict_apply_univ,Measure.map_apply_of_aemeasurable
    (Coarea.chart_symm_aemeasurable b₀ hg hc).restrict MeasurableSet.univ,preimage_univ] at he
  exact (he.symm.trans_le ((h.measure_bounds hg hc hs.nullMeasurableSet).1 univ)).trans_eq
    (by rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ])

namespace AtlasData
variable (A : AtlasData hg)

theorem chart_ball_le (q : A.Index) (r : ℝ) :
    A.μ ((A.chart q).source ∩ (A.chart q) ⁻¹' Metric.ball 0 r) ≤
      ENNReal.ofReal (A.Λ ^ (3/2:ℝ)) * volume (Metric.ball (0:X) r) := by
  have hm := ((A.chart q).continuousOn.isOpen_inter_preimage (A.chart q).open_source
    (Metric.isOpen_ball (x := (0:X)) (ε := r))).measurableSet
  exact (chart_volume_le hg (A.atlas q) ((A.comparison q).mono inter_subset_left) hm).trans
    (mul_le_mul_right (measure_mono (image_subset_iff.mpr inter_subset_right)) _)

def capVolume (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (A.Λ ^ (3/2:ℝ)) *
    (A.nc * volume (Metric.ball (0:X) 1) + volume (Metric.ball (0:X) (s+1)))

theorem cap_volume (he : A.ne = 1) (s : ℝ) :
    A.μ (endCore A.ends s) ≤ A.capVolume s := by
  let U (q : A.Index) (r : ℝ) := (A.chart q).source ∩ (A.chart q) ⁻¹' Metric.ball 0 r
  let i : Fin A.ne := ⟨0,A.count⟩
  have hsub : endCore A.ends s ⊆ (⋃ j, U (.inr j) 1) ∪ U (.inl i) (s+1) := by
    intro p hp
    by_cases h : p ∈ ⋃ j, endTail (A.ends j) (4*A.R₀)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      have hh : j = i := Fin.ext (by have := j.isLt; unfold i; simp; omega)
      subst j
      refine Or.inr ⟨hj.1,?_⟩
      change A.ends i p ∈ Metric.ball (0:X) (s+1)
      rw [Metric.mem_ball,dist_zero_right]
      exact ((A.core_on_end i s hj.1).mp hp).trans_lt (lt_add_one s)
    · exact Or.inl (A.cover h)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum
    (fun j => A.chart_ball_le (.inr j) 1))) (A.chart_ball_le (.inl i) (s+1))).trans_eq ?_
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    capVolume,mul_add,mul_left_comm]

theorem caps (he : A.ne = 1) {s : ℝ} (hs : 4*A.R₀ ≤ s) :
    IsCompact (endCore A.ends s) ∧ endCore A.ends s ⊆ interior (endCore A.ends (s+1)) ∧
      A.μ (endCore A.ends s) ≤ A.capVolume s :=
  ⟨A.cap_compact s,A.cap_interior hs,A.cap_volume he s⟩

end AtlasData
end Curvature.Weighted.Elliptic
