import Curvature.Weighted.Elliptic.Norms

/-!
# Compact caps and closed partition supports

`st:fd016-1:ae-setting` and the geometric part of
`st:fd016-1:ae-arrays`. The tail of an end cutoff image contains
the entire closed exterior at radius four times the threshold.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace CoreAtlas
variable (A : CoreAtlas M)

theorem radius_pos : 0 < A.R₀ := zero_lt_one.trans_le A.radius

theorem end_mem (i : Fin A.ne) {x : X} : x ∈ (A.ends i).target ↔ A.R₀ < ‖x‖ := by
  rw [A.end_target i]
  rfl

theorem core_ball (j : Fin A.nc) {r : ℝ} (hr : r < 3) :
    IsCompact ((A.cores j).symm '' Metric.closedBall 0 r) := by
  refine (isCompact_closedBall _ _).image_of_continuousOn
    ((A.cores j).continuousOn_symm.mono ?_)
  rw [A.core_target j]
  exact Metric.closedBall_subset_ball hr

theorem compact : IsCompact (Green.endCore A.ends (4*A.R₀)) := by
  refine (isCompact_iUnion fun j => A.core_ball j (r := 1) (by norm_num)).of_isClosed_subset
    (Green.endCore_closed _ _) ?_
  intro p hp
  obtain ⟨j,hj,hx⟩ := mem_iUnion.mp (A.cover hp)
  exact mem_iUnion.mpr ⟨j,A.cores j p,Metric.ball_subset_closedBall hx,(A.cores j).left_inv hj⟩

theorem core_compact (j : Fin A.nc) : IsCompact (tsupport (A.ζ (.inr j))) := by
  refine (A.core_ball j (r := 2) (by norm_num)).of_isClosed_subset (isClosed_tsupport _) ?_
  intro p hp
  obtain ⟨hs,hx⟩ := A.core_support j hp
  exact ⟨A.cores j p,Metric.ball_subset_closedBall hx,(A.cores j).left_inv hs⟩

theorem cap_compact (R : ℝ) : IsCompact (Green.endCore A.ends R) := by
  let S := Metric.closedBall (0:X) R \ Metric.ball 0 (4*A.R₀)
  have hc : IsCompact S := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  have hs (i : Fin A.ne) : S ⊆ (A.ends i).target := by
    intro x hx
    apply (A.end_mem i).mpr
    have hh := hx.2
    rw [Metric.mem_ball,dist_zero_right,not_lt] at hh
    linarith [A.radius]
  have hi (i : Fin A.ne) : IsCompact ((A.ends i).symm '' S) :=
    hc.image_of_continuousOn ((A.ends i).continuousOn_symm.mono (hs i))
  refine (A.compact.union (isCompact_iUnion hi)).of_isClosed_subset
    (Green.endCore_closed _ _) ?_
  intro p hp
  by_cases hm : p ∈ ⋃ i, Green.endTail (A.ends i) (4*A.R₀)
  · obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hm
    have hr : ‖A.ends i p‖ ≤ R := le_of_not_gt fun h =>
      hp (mem_iUnion.mpr ⟨i,hi,h⟩)
    change 4*A.R₀ < ‖A.ends i p‖ at hx
    exact Or.inr (mem_iUnion.mpr ⟨i,A.ends i p,⟨by rwa [Metric.mem_closedBall,dist_zero_right],
      by rw [Metric.mem_ball,dist_zero_right]; exact hx.not_gt⟩,(A.ends i).left_inv hi⟩)
  · exact Or.inl hm

theorem core_on_end (i : Fin A.ne) (R : ℝ) {p : M} (hp : p ∈ (A.ends i).source) :
    p ∈ Green.endCore A.ends R ↔ ‖A.ends i p‖ ≤ R := by
  constructor
  · intro h
    exact le_of_not_gt fun h' => h (mem_iUnion.mpr ⟨i,hp,h'⟩)
  intro h hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  have he : i = j := by_contra fun hn =>
    disjoint_left.mp (A.separated hn) (subset_closure hp) (subset_closure hj.1)
  subst j
  exact h.not_gt hj.2

theorem closed_image (q : A.Index) : IsClosed (A.chart q '' tsupport (A.ζ q)) := by
  cases q with
  | inr j =>
    exact ((A.core_compact j).image_of_continuousOn
      ((A.cores j).continuousOn.mono (A.support_source (.inr j)))).isClosed
  | inl i =>
    let F := tsupport (A.ζ (.inl i))
    let S := Green.endCore A.ends (4*A.R₀) ∩ F
    have hc : IsCompact S := A.compact.inter_right (isClosed_tsupport _)
    have hsub : S ⊆ (A.ends i).source := inter_subset_right.trans (A.end_support i)
    have he : A.ends i '' F =
        (A.ends i '' S) ∪ {x : X | 4*A.R₀ ≤ ‖x‖} := by
      ext x
      constructor
      · rintro ⟨p,hp,rfl⟩
        rcases le_total ‖A.ends i p‖ (4*A.R₀) with h|h
        · exact Or.inl ⟨p,⟨(A.core_on_end i _ (A.end_support i hp)).mpr h,hp⟩,rfl⟩
        · exact Or.inr h
      · rintro (⟨p,hp,rfl⟩|hx)
        · exact ⟨p,hp.2,rfl⟩
        change 4*A.R₀ ≤ ‖x‖ at hx
        have ht := (A.end_mem i).mpr (show A.R₀ < ‖x‖ by linarith [A.radius])
        refine ⟨(A.ends i).symm x,subset_tsupport _ ?_,(A.ends i).right_inv ht⟩
        have hh : (A.ends i).symm x ∈ Green.endTail (A.ends i) (2*A.R₀) := by
          refine ⟨(A.ends i).map_target ht,?_⟩
          change 2*A.R₀ < ‖A.ends i ((A.ends i).symm x)‖
          rw [(A.ends i).right_inv ht]
          linarith [A.radius]
        exact (A.plateau i _ hh).trans_ne one_ne_zero
    change IsClosed (A.ends i '' F)
    rw [he]
    exact (hc.image_of_continuousOn ((A.ends i).continuousOn.mono hsub)).isClosed.union
      (isClosed_le continuous_const continuous_norm)

theorem image_target (q : A.Index) : A.chart q '' tsupport (A.ζ q) ⊆ (A.chart q).target :=
  image_subset_iff.mpr fun _ hp => (A.chart q).map_source (A.support_source q hp)

theorem positive_cutoff (p : M) : ∃ q : A.Index, 0 < A.ζ q p := by
  by_contra! h
  have he : ∑ q, A.ζ q p ≤ 0 := Finset.sum_nonpos fun q _ => h q
  rw [A.partition p] at he
  exact one_pos.not_ge he

theorem cover_all : ⋃ q, (A.chart q).source = univ := by
  refine iUnion_eq_univ_iff.mpr fun p => ?_
  obtain ⟨q,hq⟩ := A.positive_cutoff p
  exact ⟨q,A.support_source q (subset_tsupport _ hq.ne')⟩

def coordinateWeight (q : A.Index) (x : X) : ℝ :=
  Sum.elim (fun _ => weight x) (fun _ => (1:ℝ)) q

theorem coordinateWeight_pos (q : A.Index) (x : X) : 0 < A.coordinateWeight q x := by
  cases q with
  | inl _ => exact weight_pos x
  | inr _ => exact one_pos

theorem coordinateWeight_continuous (q : A.Index) : Continuous (A.coordinateWeight q) := by
  cases q with
  | inl _ => exact weight_smooth.continuous
  | inr _ => exact continuous_const

theorem w_pos (p : M) : 0 < A.w p := zero_lt_one.trans_le (A.w_one p)

private theorem ratio_compact (q : A.Index) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (A.chart q).source ∧
      ∀ p ∈ tsupport (A.ζ q), p ∉ K → A.w p = A.coordinateWeight q (A.chart q p) := by
  cases q with
  | inr j =>
    exact ⟨_,A.core_compact j,A.support_source (.inr j),fun _ h hn => (hn h).elim⟩
  | inl i =>
    refine ⟨_,A.compact.inter_right (isClosed_tsupport (A.ζ (.inl i))),
      inter_subset_right.trans (A.end_support i),fun p hp hn => ?_⟩
    have hs := A.end_support i hp
    have hx : 4*A.R₀ < ‖A.ends i p‖ := lt_of_not_ge fun h =>
      hn ⟨(A.core_on_end i _ hs).mpr h,hp⟩
    have he := A.w_end i (A.ends i p) (by linarith [A.radius])
    rw [(A.ends i).left_inv hs] at he
    exact he

theorem weight_ratio (q : A.Index) (t : ℝ) : ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ p ∈ tsupport (A.ζ q),
      ENNReal.ofReal (A.w p ^ t) ≤ C * ENNReal.ofReal (A.coordinateWeight q (A.chart q p) ^ t) ∧
      ENNReal.ofReal (A.coordinateWeight q (A.chart q p) ^ t) ≤ C * ENNReal.ofReal (A.w p ^ t) := by
  obtain ⟨K,hK,hs,he⟩ := A.ratio_compact q
  let a := fun p => A.w p ^ t
  let b := fun p => A.coordinateWeight q (A.chart q p) ^ t
  have ha (p) : 0 < a p := Real.rpow_pos_of_pos (A.w_pos p) t
  have hb (p) : 0 < b p := Real.rpow_pos_of_pos (A.coordinateWeight_pos q _) t
  have hca : ContinuousOn a K := (A.w_smooth.continuous.continuousOn).rpow_const
    fun p _ => Or.inl (A.w_pos p).ne'
  have hcb : ContinuousOn b K :=
    ((A.coordinateWeight_continuous q).comp_continuousOn
      ((A.chart q).continuousOn.mono hs)).rpow_const
        fun p _ => Or.inl (A.coordinateWeight_pos q _).ne'
  obtain ⟨C,hC⟩ := hK.bddAbove_image
    ((hca.div hcb (fun p _ => (hb p).ne')).sup (hcb.div hca (fun p _ => (ha p).ne')))
  have hp : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  refine ⟨ENNReal.ofReal (max 1 C),ENNReal.ofReal_lt_top,fun p h => ?_⟩
  have hbnd : max (a p / b p) (b p / a p) ≤ max 1 C := by
    by_cases hk : p ∈ K
    · exact le_trans (hC ⟨p,hk,rfl⟩) (le_max_right _ _)
    have he' : a p = b p := congrArg (· ^ t) (he p h hk)
    rw [he',div_self (hb p).ne',max_self]
    exact le_max_left _ _
  rw [← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul hp]
  exact ⟨ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hb p)).mp (max_le_iff.mp hbnd).1),
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ (ha p)).mp (max_le_iff.mp hbnd).2)⟩

end CoreAtlas

namespace AtlasData
variable (A : AtlasData hg)

def aeEnds : Green.AEEnds hg A.ne A.R₀ A.Λ where
  count := A.count
  radius := A.radius_pos
  one := A.one
  chart := A.ends
  atlas := A.end_atlas
  target := A.end_target
  disjoint := fun _ _ h => (A.separated h).mono subset_closure subset_closure
  compact := fun R _ => A.cap_compact R
  comparison := A.end_comparison

end AtlasData
end Curvature.Weighted.Elliptic
