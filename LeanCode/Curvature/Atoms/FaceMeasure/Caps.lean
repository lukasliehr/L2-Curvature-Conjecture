import Curvature.Atoms.FaceMeasure.SectionChart

/-!
# Interior and cap sections

Lemma 105.1 (`st:fb156-1:face-measure`). At a cap, the two free
half-space coordinates parametrize the level. The boundary clock
takes only two values, so this parametrization works in an open
neighbourhood of each boundary point after excluding the other cap.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms
open Bel.Boundary
local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

private theorem boundary_coord {p q : M} (hq : q ∈ (extChartAt A p).source) :
    (A).IsBoundaryPoint q ↔ extChartAt A p q 0 = 0 := by
  have hq' := hq
  rw [extChartAt_source] at hq'
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := A) one_ne_zero
      (chart_mem_atlas (EuclideanHalfSpace 3) p) hq']
  change extChartAt A p q ∉ interior (extChartAt A p).target ↔ _
  have hx := (extChartAt A p).map_source hq
  rw [extChartAt_target] at hx ⊢
  rw [interior_inter, ((chartAt (EuclideanHalfSpace 3) p).open_target.preimage
    (A).continuous_symm).interior_eq, interior_range_modelWithCornersEuclideanHalfSpace]
  rw [mem_inter_iff, and_iff_right hx.1, mem_setOf_eq, not_lt]
  exact ⟨fun h => le_antisymm h (chartAt (EuclideanHalfSpace 3) p q).property, fun h => h.le⟩

private theorem insert_project {u : E} (hu : u 0 = 0) :
    prependTime 2 (0, ((prependTime 2).symm u).2) = u := by
  obtain ⟨⟨t,y⟩,rfl⟩ := (prependTime 2).surjective u
  have ht : t = 0 := (prependTime_first t y).symm.trans hu
  rw [ContinuousLinearEquiv.symm_apply_apply, ht]

private theorem boundary_chart {f : M → ℝ} {p : M} {s : ℝ} {V : Set M}
    (ho : IsOpen V) (hp : p ∈ V) (he : ∀ q ∈ V, f q = s ↔ (A).IsBoundaryPoint q) :
    ∃ C : SectionChart f s, p ∈ C.U := by
  let e := extChartAt A p
  let i := fun y : Plane => prependTime 2 (0,y)
  let π := fun u : E => ((prependTime 2).symm u).2
  have hi : ContDiff ℝ ∞ i := (prependTime 2).contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hπ : ContDiff ℝ ∞ π := (prependTime 2).symm.contDiff.snd
  have ho' : IsOpen (i ⁻¹' e.target) := by
    have hr : i ⁻¹' range (A) = univ := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact eq_univ_of_forall fun y => (prependTime_first 0 y).ge
    dsimp only [e]
    rw [extChartAt_target, preimage_inter, hr, inter_univ]
    exact ((chartAt (EuclideanHalfSpace 3) p).open_target.preimage
      (A).continuous_symm).preimage hi.continuous
  let Y := (i ⁻¹' e.target) ∩ (e.symm ∘ i) ⁻¹' V
  have hm : ContMDiffOn S A ∞ (e.symm ∘ i) (i ⁻¹' e.target) :=
    (contMDiffOn_extChartAt_symm _).comp hi.contMDiff.contMDiffOn (mapsTo_preimage _ _)
  have hx : ContMDiffOn A S ∞ (π ∘ e) e.source :=
    hπ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.mono
      (fun _ hx => (extChartAt_source (I := A) p).le hx))
  refine ⟨⟨e.source ∩ V, Y, π ∘ e, e.symm ∘ i,
    (isOpen_extChartAt_source _).inter ho, hm.continuousOn.isOpen_inter_preimage ho' ho,
    hx.mono inter_subset_left, hm.mono inter_subset_left, ?_, ?_, ?_, ?_, ?_⟩,
    mem_extChartAt_source p, hp⟩
  · intro y hy
    apply (he _ hy.2).mpr
    apply (boundary_coord (e.map_target hy.1)).mpr
    change e (e.symm (i y)) 0 = 0
    rw [e.right_inv hy.1]
    exact prependTime_first 0 y
  · exact fun _ hy => ⟨e.map_target hy.1, hy.2⟩
  · intro q hq h
    have H : i (π (e q)) = e q := insert_project ((boundary_coord hq.1).mp ((he q hq.2).mp h))
    change i (π (e q)) ∈ e.target ∧ e.symm (i (π (e q))) ∈ V
    rw [H, e.left_inv hq.1]
    exact ⟨e.map_source hq.1, hq.2⟩
  · intro q hq h
    exact (congrArg e.symm (insert_project ((boundary_coord hq.1).mp
      ((he q hq.2).mp h)))).trans (e.left_inv hq.1)
  · intro y hy
    change π (e (e.symm (i y))) = y
    rw [e.right_inv hy.1]
    exact congrArg Prod.snd ((prependTime 2).symm_apply_apply (0,y))

namespace NullFace
variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j) [IsManifold J ∞ N]

include h

theorem adapted {p : M} (hp : (A).IsInteriorPoint p) :
    Nonempty (Adapted A p (t ∘ j)) := by
  have hn : mfderiv A R (t ∘ j) p ≠ 0 := by
    obtain ⟨v,hv⟩ := h.time_surjective p 1
    intro hz
    change mvfderiv A (t ∘ j) p = 0 at hz
    rw [hz, zero_apply] at hv
    exact zero_ne_one hv
  obtain ⟨C,_⟩ := Bel.LevelCoordinate.manifold (n := 2) hp isOpen_univ
    (mem_univ p) h.smooth_time.contMDiffOn hn
  exact ⟨C⟩

omit [IsManifold J ∞ N] [IsManifold (𝓡∂ 3) ∞ M] in
theorem interval_subset {p : M} (C : Adapted A p (t ∘ j)) : Ioo C.a C.b ⊆ Ioo a b := by
  conv_rhs => rw [← interior_Icc]
  apply interior_maximal _ isOpen_Ioo
  intro s hs
  have hy : (C.e p).2 ∈ C.Y := ((Bel.LevelCoordinate.Chart.target C).le (C.e.map_source C.mem)).2
  rw [← C.level hs hy]
  exact h.values _

theorem interior_iff (p : M) : (A).IsInteriorPoint p ↔ t (j p) ∈ Ioo a b := by
  constructor
  · intro hp
    obtain ⟨C⟩ := h.adapted hp
    exact h.interval_subset C C.time_mem
  · intro hp
    by_contra hn
    rcases h.boundary p (((A).isBoundaryPoint_iff_not_isInteriorPoint p).mpr hn) with hl | hr
    · exact hp.1.ne hl.symm
    · exact hp.2.ne hr

theorem boundary_iff (p : M) : (A).IsBoundaryPoint p ↔ t (j p) = a ∨ t (j p) = b := by
  refine ⟨h.boundary p, ?_⟩
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h.interior_iff]
  rintro (he | he) <;> simp [he]

omit [IsManifold J ∞ N] [IsManifold (𝓡∂ 3) ∞ M] in
theorem cap_open (s : ℝ) :
    IsOpen {p : (A).boundary M | t (j p.val) = s} := by
  let B := ({a,b} : Set ℝ) \ {s}
  have hb : IsClosed B := ((finite_singleton b).insert a).sdiff.isClosed
  have he : {p : (A).boundary M | t (j p.val) = s} =
      ((t ∘ j) ∘ Subtype.val) ⁻¹' Bᶜ := by
    ext p
    have hh : t (j p.val) ∈ ({a,b} : Set ℝ) := h.boundary _ p.property
    simp [B, hh]
  rw [he]
  exact hb.isOpen_compl.preimage (h.smooth_time.continuous.comp continuous_subtype_val)

theorem charts (s : ℝ) : HasSectionCharts (t ∘ j) s := by
  intro p
  have he : t (j p.val) = s := p.property
  by_cases hp : (A).IsInteriorPoint p.val
  · obtain ⟨C⟩ := h.adapted hp
    have hs : s ∈ Ioo C.a C.b := (congrArg (· ∈ Ioo C.a C.b) he).mp C.time_mem
    exact ⟨SectionChart.ofAdapted C hs, C.mem⟩
  · have hb := ((A).isBoundaryPoint_iff_not_isInteriorPoint p.val).mpr hp
    have hc : s = a ∨ s = b := by rw [← he]; exact h.boundary _ hb
    let B := ({a,b} : Set ℝ) \ {s}
    have hB : IsClosed B := ((finite_singleton b).insert a).sdiff.isClosed
    have hpB : p.val ∈ (t ∘ j) ⁻¹' Bᶜ := fun hB' => hB'.2 he
    refine boundary_chart (hB.isOpen_compl.preimage h.smooth_time.continuous) hpB ?_
    intro q hq
    rw [h.boundary_iff]
    exact ⟨fun hq' => (congrArg (fun u => u = a ∨ u = b) hq').mpr hc,
      fun hq' => by_contra fun hn => hq ⟨hq',hn⟩⟩

end NullFace
end Curvature.Atoms
