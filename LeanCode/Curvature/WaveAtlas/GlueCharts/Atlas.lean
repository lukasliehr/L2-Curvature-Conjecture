import Curvature.Cartan.CurvatureSign.Local

/-!
# Maximal atlas for a family of boundary charts

For `st:fm203-1:glue-charts`, smoothness on the model range
means existence of open representatives. Maximality uses this
extension convention. The resulting charts also belong to the
mathlib maximal atlas for within-derivatives.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.WaveAtlas.GlueCharts

open Cap (Change SmoothChart)

variable {E H S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace S] {I : ModelWithCorners ℝ E H}

/-- Smooth transitions in one specified order. -/
def Transition (I : ModelWithCorners ℝ E H) (a c : OpenPartialHomeomorph S H) : Prop :=
  ∀ p ∈ a.source, p ∈ c.source → Nonempty (Change I a c p)

theorem transition_smooth {a c : OpenPartialHomeomorph S H} (h : Transition I a c) :
    ContDiffOn ℝ ∞ (I ∘ a.symm ≫ₕ c ∘ I.symm)
      (I.symm ⁻¹' (a.symm ≫ₕ c).source ∩ range I) := by
  let D := I.symm ⁻¹' (a.symm ≫ₕ c).source ∩ range I
  have ht (x : E) (hx : x ∈ D) : x ∈ (a.extend I).target := by
    rw [a.extend_target]
    exact ⟨hx.1.1,hx.2⟩
  have ha (x : E) (hx : x ∈ D) : (a.extend I).symm x ∈ a.source := by
    rw [← a.extend_source (I := I)]
    exact (a.extend I).map_target (ht _ hx)
  intro x hx
  obtain ⟨F⟩ := h _ (ha _ hx) hx.1.2
  have hm : x ∈ F.domain := by
    have hh := F.mem
    rwa [(a.extend I).right_inv (ht x hx)] at hh
  refine (F.smooth.contDiffAt (F.open_domain.mem_nhds hm)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
    ?_ hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (F.open_domain.mem_nhds hm)]
    with y hy hw
  have he := (a.extend I).right_inv (ht y hy)
  have hh := F.agrees _ (ha y hy) (he.symm ▸ hw)
  rw [he] at hh
  exact hh.symm

/-- The generating charts may be indexed by their original cover
members and chart names. No finiteness of the cover is required. -/
structure Generators (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S] (ι : Type*) where
  chart : ι → OpenPartialHomeomorph S H
  cover : ∀ p, ∃ i, p ∈ (chart i).source
  change : ∀ i j, Transition I (chart i) (chart j)

namespace Generators
variable (A : Generators I S ι) {a c : OpenPartialHomeomorph S H}

def index (p : S) := (A.cover p).choose

theorem mem (p : S) : p ∈ (A.chart (A.index p)).source := (A.cover p).choose_spec

def complete : Set (OpenPartialHomeomorph S H) :=
  {e | ∀ i, Transition I (A.chart i) e ∧ Transition I e (A.chart i)}

theorem basic (i : ι) : A.chart i ∈ A.complete := fun j => ⟨A.change j i,A.change i j⟩

theorem compatible (ha : a ∈ A.complete) (hc : c ∈ A.complete) : Transition I a c := by
  intro p h₁ h₂
  let i := A.index p
  obtain ⟨F⟩ := (ha i).2 p h₁ (A.mem p)
  obtain ⟨G⟩ := (hc i).1 p (A.mem p) h₂
  exact ⟨F.thenChange G h₁⟩

theorem maximal :
    a ∈ A.complete ↔ ∀ c ∈ A.complete, Transition I a c ∧ Transition I c a :=
  ⟨fun ha _ hc => ⟨A.compatible ha hc,A.compatible hc ha⟩,
    fun h i => (h _ (A.basic i)).symm⟩

@[implicit_reducible] def charted : ChartedSpace H S where
  atlas := A.complete
  chartAt p := A.chart (A.index p)
  mem_chart_source p := A.mem p
  chart_mem_atlas _ := A.basic _

theorem manifold : letI := A.charted
    IsManifold I ∞ S := by
  letI := A.charted
  exact isManifold_of_contDiffOn I ∞ S fun _ _ ha hc => transition_smooth (A.compatible ha hc)

theorem extensions : letI := A.charted
    HasChartExtensions I I (id : S → S) := by
  letI := A.charted
  intro p a c hp hc
  change p ∈ (extChartAt I c).source at hc
  rw [extChartAt_source] at hp hc
  obtain ⟨F⟩ := A.change (A.index a) (A.index c) p hp hc
  refine ⟨F.f,F.domain,F.open_domain,F.mem,F.smooth,?_,?_⟩
  · intro z hz h
    change z ∈ (extChartAt I c).source
    rw [extChartAt_source]
    rw [extChartAt_source] at hz
    exact F.mapsTo z hz h
  · intro z hz h
    rw [extChartAt_source] at hz
    exact F.agrees z hz h

theorem smooth_model [FiniteDimensional ℝ E] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] (hd : 1 ≤ Module.finrank ℝ E) :
    letI := A.charted
    Coarea.SmoothModel I S := by
  letI := A.charted
  exact ⟨hd,inferInstance,inferInstance,inferInstance,A.manifold,A.extensions⟩

def smoothChart (h : a ∈ A.complete) : letI := A.charted
    SmoothChart I S := by
  letI := A.charted
  letI := A.manifold
  exact ⟨a,IsManifold.subset_maximalAtlas h,fun p hp => (h (A.index p)).1 p (A.mem p) hp,
    fun p hp => (h (A.index p)).2 p hp (A.mem p)⟩

/-- Smooth charts in the project convention are exactly the members
of the enlarged atlas, also at boundary points. -/
theorem smooth_iff :
    a ∈ A.complete ↔ (letI := A.charted
      ∃ e : SmoothChart I S, e.chart = a) := by
  letI := A.charted
  refine ⟨fun ha => ⟨A.smoothChart ha,rfl⟩,?_⟩
  rintro ⟨e,rfl⟩ i
  constructor
  · intro p hi hp
    obtain ⟨F⟩ := A.change i (A.index p) p hi (A.mem p)
    exact ⟨F.thenChange (e.fromCenter p hp).some hi⟩
  · intro p hp hi
    obtain ⟨F⟩ := A.change (A.index p) i p (A.mem p) hi
    exact ⟨(e.toCenter p hp).some.thenChange F hp⟩

end Generators
end Curvature.WaveAtlas.GlueCharts
