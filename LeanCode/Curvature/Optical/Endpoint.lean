import Curvature.Optical.Flow.Joint

/-!
# Attaining a finite endpoint of an ordinary trajectory

Lemma 29.14 (`st:fd031-1:compact-endpoint`). The open domain of
the local flow contains the diagonal over the whole compact set.
The tube lemma gives a common time margin. Recentring the solution
then gives an extension in the original, possibly reversed, direction.
No estimates on derivatives in the time direction are needed.
-/

open Filter Metric Set Curvature.Parabolic
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U Q : Set (ℝ × E)} {V : ℝ × E → E}

/-- The order-one spatial hypothesis in ordinary derivative notation. -/
theorem spatialRegular_one (hc : ContinuousOn V U)
    (hd : ∀ p ∈ U, DifferentiableAt ℝ (fun x => V (p.1,x)) p.2)
    (hf : ContinuousOn (spatialDeriv V) U) : SpatialRegular 1 U V := by
  refine ⟨hc,?_,?_⟩
  · intro j hj
    have hu : j ≤ 1 := by exact_mod_cast hj
    interval_cases j
    · exact ((continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp_continuousOn hc).congr
        fun p _ => spatialJet_zero V p
    · let e := continuousMultilinearCurryFin1 ℝ E E
      refine (e.symm.continuous.comp_continuousOn hf).congr fun p _ => ?_
      apply e.eq_symm_apply.mpr
      ext x
      simp [spatialJet,spatialDeriv,e]
  · intro j hj p hp
    have hu : j < 1 := by exact_mod_cast hj
    obtain rfl : j = 0 := by omega
    rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E E).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp
      p.2 (hd p hp)

variable [FiniteDimensional ℝ E] {k : ℕ∞} {a b s : ℝ} {I : Set ℝ} {z : ℝ → E}
    (ho : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)
    (hq : IsCompact Q) (hu : Q ⊆ U)

include ho hv hk hq hu

theorem compact_time_margin :
    ∃ r > 0, ∀ p ∈ Q, Icc (p.1 - r) (p.1 + r) ⊆ flowTime U V p.1 p.2 := by
  let A := (fun z : (ℝ × E) × ℝ => (z.1.1 + z.2,z.1)) ⁻¹' flowDomain U V
  have ha : IsOpen A := (isOpen_flowDomain ho hv hk).preimage (by fun_prop)
  have he : Q ×ˢ ({0} : Set ℝ) ⊆ A := by
    rintro ⟨⟨t,x⟩,s⟩ ⟨hp,(rfl : s = 0)⟩
    change t + 0 ∈ flowTime U V t x
    rw [add_zero]
    exact (flow_initial ho hv hk (hu hp)).1
  obtain ⟨B,W,_,hw,hB,hW,hBW⟩ := generalized_tube_lemma hq isCompact_singleton ha he
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (hw.mem_nhds (hW (mem_singleton _)))
  refine ⟨r,hr,fun p hp t ht => ?_⟩
  have ht' : t - p.1 ∈ closedBall (0:ℝ) r := by
    rw [Real.closedBall_eq_Icc]
    constructor <;> linarith [ht.1,ht.2]
  have h := hBW (show (p,t-p.1) ∈ B ×ˢ W from ⟨hB hp,hsub ht'⟩)
  change p.1 + (t - p.1) ∈ flowTime U V p.1 p.2 at h
  rwa [add_sub_cancel] at h

theorem Solution.compact_margin (hz : Solution U V I z) (hs : s ∈ I)
    (hgraph : ∀ t ∈ I, (t,z t) ∈ Q) :
    ∃ r > 0, ∀ t ∈ I, Icc (t - r) (t + r) ⊆ flowTime U V s (z s) := by
  obtain ⟨r,hr,h⟩ := compact_time_margin ho hv hk hq hu
  refine ⟨r,hr,fun t ht => ?_⟩
  have hm := (flow_reverse ho hv hk (hz.subset_flowTime hs rfl ht)).1
  rw [hz.flow_eq ho hv hk hs rfl ht] at hm
  rw [← hm]
  exact h _ (hgraph t ht)

theorem compact_right (hab : a < b) (hz : Solution U V (Ico a b) z)
    (hgraph : ∀ t ∈ Ico a b, (t,z t) ∈ Q) :
    ∃ δ > 0, ∃ w, Solution U V (Icc a (b+δ)) w ∧ EqOn w z (Ico a b) := by
  have ha := left_mem_Ico.mpr hab
  obtain ⟨r,hr,h⟩ := hz.compact_margin ho hv hk hq hu ha hgraph
  let δ := min (r/2) ((b-a)/2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos (sub_pos.mpr hab))
  have hr' : δ ≤ r/2 := min_le_left _ _
  have hb' : δ ≤ (b-a)/2 := min_le_right _ _
  have hb : b-δ ∈ Ico a b := ⟨by linarith, by linarith⟩
  have hm := h (b-δ) hb (show b+δ ∈ Icc (b-δ-r) (b-δ+r) from ⟨by linarith,by linarith⟩)
  have hw := flow_solution ho hv hk (hz.graph a ha)
  exact ⟨δ,hδ,_,hw.restrict (hw.interval.out (hz.subset_flowTime ha rfl ha) hm)
    (nonempty_Icc.mpr (by linarith)) ordConnected_Icc,fun t ht => hz.flow_eq ho hv hk ha rfl ht⟩

theorem compact_left (hab : a < b) (hz : Solution U V (Ioc a b) z)
    (hgraph : ∀ t ∈ Ioc a b, (t,z t) ∈ Q) :
    ∃ δ > 0, ∃ w, Solution U V (Icc (a-δ) b) w ∧ EqOn w z (Ioc a b) := by
  have hb := right_mem_Ioc.mpr hab
  obtain ⟨r,hr,h⟩ := hz.compact_margin ho hv hk hq hu hb hgraph
  let δ := min (r/2) ((b-a)/2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos (sub_pos.mpr hab))
  have hr' : δ ≤ r/2 := min_le_left _ _
  have ha' : δ ≤ (b-a)/2 := min_le_right _ _
  have ha : a+δ ∈ Ioc a b := ⟨by linarith, by linarith⟩
  have hm := h (a+δ) ha (show a-δ ∈ Icc (a+δ-r) (a+δ+r) from ⟨by linarith,by linarith⟩)
  have hw := flow_solution ho hv hk (hz.graph b hb)
  exact ⟨δ,hδ,_,hw.restrict (hw.interval.out hm (hz.subset_flowTime hb rfl hb))
    (nonempty_Icc.mpr (by linarith)) ordConnected_Icc,fun t ht => hz.flow_eq ho hv hk hb rfl ht⟩

end Curvature.Optical
