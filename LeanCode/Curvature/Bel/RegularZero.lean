import Curvature.Bel.LevelCoordinate
import Curvature.Measure.ChartDensity.Volume
import Mathlib.Analysis.Convex.Measure

/-!
# The regular part of a zero level is null

Lemma 19.25 (`st:fd021-1:regular-zero`). Only absolute continuity in
the preferred charts is used. Local boundedness of the density is not
needed. The model may have corners, since the frontier of its convex
range has zero Lebesgue measure.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ContDiff ENNReal Topology Manifold
noncomputable section

namespace Curvature.Bel
open Sobolev (Domain)

variable {n : ℕ} {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [MeasurableSpace M] {I : ModelWithCorners ℝ (Domain (n+1)) H} {μ : Measure M}

/-- Chart densities are taken on the appropriate part of the full
Euclidean coordinate space. Values outside the target are irrelevant. -/
def HasChartDensity (I : ModelWithCorners ℝ (Domain (n+1)) H) (μ : Measure M) : Prop :=
  ∀ a : M, ∃ w : Domain (n+1) → ℝ≥0∞, ∀ A : Set M, MeasurableSet A →
    A ⊆ (extChartAt I a).source → μ A = ∫⁻ y in extChartAt I a '' A, w y

theorem HasChartDensity.null (hd : HasChartDensity I μ) (a : M) {A : Set M}
    (hm : MeasurableSet A) (hs : A ⊆ (extChartAt I a).source)
    (hz : MeasureTheory.volume (extChartAt I a '' A) = 0) : μ A = 0 := by
  obtain ⟨_,he⟩ := hd a
  rw [he A hm hs,Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure]

variable [BorelSpace M] [SecondCountableTopology M] [IsManifold I ∞ M]

theorem HasChartDensity.boundary (hd : HasChartDensity I μ) : μ (I.boundary M) = 0 := by
  have hm := (ModelWithCorners.isClosed_boundary (M := M) (I := I) one_ne_zero).measurableSet
  apply measure_null_of_locally_null
  intro a _
  let C := extChartAt I a
  have ho : IsOpen C.source := isOpen_extChartAt_source a
  refine ⟨C.source ∩ I.boundary M, inter_mem (mem_nhdsWithin_of_mem_nhds
    (ho.mem_nhds (mem_extChartAt_source a))) self_mem_nhdsWithin,
    hd.null a (ho.measurableSet.inter hm) inter_subset_left ?_⟩
  apply measure_mono_null _ (I.convex_range.addHaar_frontier MeasureTheory.volume)
  rintro _ ⟨p,⟨hp,hb⟩,rfl⟩
  have hp' : p ∈ (chartAt H a).source := (extChartAt_source I a).le hp
  have ht : extChartAt I a p ∈ frontier (extChartAt I a).target :=
    (ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas (I := I) one_ne_zero
      (chart_mem_atlas H a) hp').mp hb
  have htarget := (extChartAt I a).map_source hp
  refine ⟨subset_closure (extChartAt_target_subset_range a htarget),fun h => ht.2 ?_⟩
  rw [extChartAt_target, interior_inter,
    ((chartAt H a).open_target.preimage I.continuous_symm).interior_eq]
  rw [extChartAt_target] at htarget
  exact ⟨htarget.1,h⟩

theorem regular_zero (hd : HasChartDensity I μ) {U A : Set M} {f : M → ℝ}
    (ho : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    (hm : MeasurableSet A)
    (hs : A ⊆ {p ∈ U | f p = 0 ∧ mfderiv I 𝓘(ℝ) f p ≠ 0}) :
    μ A = 0 := by
  have hi := (ModelWithCorners.isOpen_interior (M := M) (I := I) one_ne_zero).measurableSet
  have hz : μ (A ∩ I.interior M) = 0 := by
    apply measure_null_of_locally_null
    rintro a ⟨ha,ha'⟩
    obtain ⟨C,hC⟩ := LevelCoordinate.manifold (I := I) (p := a) ha' ho (hs ha).1 hf (hs ha).2.2
    let V := (extChartAt I a).source ∩ C.e.source
    have hv : IsOpen V := (isOpen_extChartAt_source a).inter C.e.open_source
    refine ⟨V ∩ (A ∩ I.interior M),inter_mem (mem_nhdsWithin_of_mem_nhds
      (hv.mem_nhds ⟨mem_extChartAt_source a,C.mem⟩)) self_mem_nhdsWithin,
      hd.null a (hv.measurableSet.inter (hm.inter hi)) (fun _ hx => hx.1.1) ?_⟩
    apply measure_mono_null _ (hC 0)
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,⟨hp.1.2,(hs hp.2.1).2.1⟩,rfl⟩
  apply measure_mono_null _ (measure_union_null hz hd.boundary)
  intro x hx
  exact (I.isInteriorPoint_or_isBoundaryPoint x).imp (fun hi => ⟨hx,hi⟩) id

end Curvature.Bel
