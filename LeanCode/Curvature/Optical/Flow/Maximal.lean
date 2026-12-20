import Curvature.Optical.Flow.Local
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Maximal solutions

Lemma 29.16, `st:optical:maximal-flow`, part06.tex lines 3708–3754.
Use all interval solutions through a point, including those with an
included endpoint. At every reachable time we extend one such solution
across the time in question. Uniqueness on overlaps lets us read off
the derivative of the maximal representative locally.
-/

open Filter Set Curvature.Parabolic
open scoped Topology ContDiff

noncomputable section

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every solution interval contributes, including singletons. -/
def flowTime (U : Set (ℝ × E)) (V : ℝ × E → E) (s : ℝ) (a : E) : Set ℝ :=
  {t | ∃ I z, Solution U V I z ∧ s ∈ I ∧ z s = a ∧ t ∈ I}

def flowDomain (U : Set (ℝ × E)) (V : ℝ × E → E) : Set (ℝ × ℝ × E) :=
  {p | p.1 ∈ flowTime U V p.2.1 p.2.2}

/-- A total representative of the solution map. Only its values on
`flowDomain` are significant. -/
def flow (U : Set (ℝ × E)) (V : ℝ × E → E) (p : ℝ × ℝ × E) : E := by
  classical
  exact if h : p.1 ∈ flowTime U V p.2.1 p.2.2 then h.choose_spec.choose p.1 else 0

def trajectory (U : Set (ℝ × E)) (V : ℝ × E → E) (s : ℝ) (a : E) (t : ℝ) : E :=
  flow U V (t, s, a)

variable {U : Set (ℝ × E)} {V : ℝ × E → E} {k : ℕ∞} {a : E} {s t : ℝ}
  {I J : Set ℝ} {z w : ℝ → E}

theorem Solution.subset_flowTime (h : Solution U V I z) (hs : s ∈ I) (he : z s = a) :
    I ⊆ flowTime U V s a :=
  fun _ ht => ⟨I, z, h, hs, he, ht⟩

theorem initial_mem (ht : t ∈ flowTime U V s a) : (s, a) ∈ U := by
  obtain ⟨I, z, h, hs, rfl, _⟩ := ht
  exact h.graph s hs

theorem flowTime_interval (U : Set (ℝ × E)) (V : ℝ × E → E) (s : ℝ) (a : E) :
    (flowTime U V s a).OrdConnected := by
  constructor
  rintro t ⟨I, z, h, hs, he, ht⟩ u ⟨J, w, h', hs', he', hu⟩
  have hc := (IsPreconnected.union s hs hs' h.interval.isPreconnected
    h'.interval.isPreconnected).ordConnected
  exact (hc.out (Or.inl ht) (Or.inr hu)).trans
    (union_subset (h.subset_flowTime hs he) (h'.subset_flowTime hs' he'))

variable [FiniteDimensional ℝ E]

theorem Solution.agree (h : Solution U V I z) (h' : Solution U V J w)
    (hU : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)
    (hs : s ∈ I) (hs' : s ∈ J) (he : z s = w s) : EqOn z w (I ∩ J) := by
  have hne : (I ∩ J).Nonempty := ⟨s, hs, hs'⟩
  have hc := h.interval.inter h'.interval
  exact (h.restrict inter_subset_left hne hc).unique (h'.restrict inter_subset_right hne hc)
    hU hv hk ⟨hs, hs'⟩ he

theorem Solution.flow_eq (h : Solution U V I z)
    (hU : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)
    (hs : s ∈ I) (he : z s = a) (ht : t ∈ I) : flow U V (t, s, a) = z t := by
  have hh := h.subset_flowTime hs he ht
  have hw := hh.choose_spec.choose_spec
  unfold flow
  dsimp only
  rw [dif_pos hh]
  exact hw.1.agree h hU hv hk hw.2.1 hs (hw.2.2.1.trans he.symm) ⟨hw.2.2.2, ht⟩

/-- Adjoin a small closed time interval inside a larger interval of local
existence. This leaves an open margin on which the two curves agree. -/
theorem Solution.extend_near (h : Solution U V I z) (hU : IsOpen U)
    (hv : SpatialRegular k U V) (hk : 1 ≤ k) (ht : t ∈ I) :
    ∃ J w, Solution U V J w ∧ I ⊆ J ∧ EqOn w z I ∧ J ∈ 𝓝 t := by
  classical
  obtain ⟨r, hr, u, hu, he⟩ := exists_local_solution hU hv hk (h.graph t ht)
  let A := Icc (t - r) (t + r)
  have htA : t ∈ interior A := mem_interior_iff_mem_nhds.mpr
    (Icc_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr))
  obtain ⟨l, b, htB, hB, hBA⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (isOpen_interior.mem_nhds htA)
  let B := Icc l b
  let w := fun s => if s ∈ I then z s else u s
  have hw : EqOn w z I := fun _ hs => if_pos hs
  have hwu : EqOn w u A := by
    intro s hs
    by_cases hI : s ∈ I
    · exact (hw hI).trans (h.agree hu hU hv hk ht (interior_subset htA) he.symm ⟨hI, hs⟩)
    · exact if_neg hI
  have hd (s : ℝ) (hs : s ∈ I ∪ B) :
      HasDerivWithinAt w (V (s, w s)) (I ∪ B) s := by
    by_cases hB' : s ∈ B
    · have hA := interior_subset (hBA hB')
      rw [hwu hA]
      exact ((hu.hasDerivWithinAt s hA).congr_of_mem (fun _ hx => hwu hx) hA).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hBA hB')))
    · have hI := hs.resolve_right hB'
      rw [hw hI]
      refine ((h.hasDerivWithinAt s hI).congr_of_mem (fun _ hx => hw hx) hI).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Bᶜ, isClosed_Icc.isOpen_compl.mem_nhds hB', fun _ hx => hx.2.resolve_right hx.1⟩
  refine ⟨I ∪ B, w, ⟨⟨t, Or.inl ht⟩, ?_, fun s hs => (hd s hs).continuousWithinAt,
    ?_, fun _ => hd⟩, subset_union_left, hw, mem_of_superset hB subset_union_right⟩
  · exact (IsPreconnected.union t ht htB h.interval.isPreconnected isPreconnected_Icc).ordConnected
  · rintro s (hs | hs)
    · rw [hw hs]
      exact h.graph s hs
    · have hA := interior_subset (hBA hs)
      rw [hwu hA]
      exact hu.graph s hA

variable (hU : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)

include hU hv hk

theorem exists_solution_near (ht : t ∈ flowTime U V s a) :
    ∃ J w, Solution U V J w ∧ s ∈ J ∧ w s = a ∧ J ∈ 𝓝 t := by
  obtain ⟨I, z, h, hs, he, ht⟩ := ht
  obtain ⟨J, w, h', hIJ, hw, hJ⟩ := h.extend_near hU hv hk ht
  exact ⟨J, w, h', hIJ hs, (hw hs).trans he, hJ⟩

theorem isOpen_flowTime (s : ℝ) (a : E) : IsOpen (flowTime U V s a) := by
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  obtain ⟨J, w, h, hs, he, hJ⟩ := exists_solution_near hU hv hk ht
  exact mem_of_superset hJ (h.subset_flowTime hs he)

theorem flow_initial (ha : (s, a) ∈ U) :
    s ∈ flowTime U V s a ∧ trajectory U V s a s = a := by
  obtain ⟨r, hr, z, h, he⟩ := exists_local_solution hU hv hk ha
  have hs : s ∈ Icc (s - r) (s + r) := ⟨sub_le_self _ hr.le, le_add_of_nonneg_right hr.le⟩
  exact ⟨h.subset_flowTime hs he hs, (h.flow_eq hU hv hk hs he hs).trans he⟩

theorem flow_solution (ha : (s, a) ∈ U) :
    Solution U V (flowTime U V s a) (trajectory U V s a) := by
  have hd (t : ℝ) (ht : t ∈ flowTime U V s a) :
      (t, trajectory U V s a t) ∈ U ∧
      HasDerivAt (trajectory U V s a) (V (t, trajectory U V s a t)) t := by
    obtain ⟨J, w, h, hs, he, hJ⟩ := exists_solution_near hU hv hk ht
    have hmem := mem_of_mem_nhds hJ
    have hEq : trajectory U V s a =ᶠ[𝓝 t] w :=
      (eventually_mem_set.mpr hJ).mono fun _ hm => h.flow_eq hU hv hk hs he hm
    rw [hEq.self_of_nhds]
    exact ⟨h.graph t hmem, ((h.hasDerivWithinAt t hmem).hasDerivAt hJ).congr_of_eventuallyEq hEq⟩
  exact ⟨⟨s, (flow_initial hU hv hk ha).1⟩, flowTime_interval _ _ _ _,
    fun t ht => (hd t ht).2.continuousAt.continuousWithinAt, fun t ht => (hd t ht).1,
    fun _ t ht => (hd t ht).2.hasDerivWithinAt⟩

theorem flow_time_C1 (ha : (s, a) ∈ U) :
    ContDiffOn ℝ 1 (trajectory U V s a) (flowTime U V s a) := by
  have h := flow_solution hU hv hk ha
  have hu : UniqueDiffOn ℝ (flowTime U V s a) := (isOpen_flowTime hU hv hk s a).uniqueDiffOn
  refine (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun t ht => (h.hasDerivWithinAt t ht).differentiableWithinAt, ?_⟩
  exact (hv.cont.comp (continuousOn_id.prodMk h.cont) (fun t ht => h.graph t ht)).congr
    fun t ht => (h.hasDerivWithinAt t ht).derivWithin (hu t ht)

theorem flow_reverse (ht : t ∈ flowTime U V s a) :
    flowTime U V t (flow U V (t, s, a)) = flowTime U V s a ∧
    flow U V (s, t, flow U V (t, s, a)) = a := by
  have ha := initial_mem ht
  have h := flow_solution hU hv hk ha
  obtain ⟨hs, he⟩ := flow_initial hU hv hk ha
  have hi := h.subset_flowTime ht (rfl : trajectory U V s a t = flow U V (t, s, a))
  have hr := (h.flow_eq hU hv hk ht rfl hs).trans he
  have h' := flow_solution hU hv hk (h.graph t ht)
  exact ⟨Subset.antisymm (h'.subset_flowTime (hi hs) hr) hi, hr⟩

end Curvature.Optical
