import Curvature.WaveAtlas.GlueCharts.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Lifting the original atlases through open inclusions

For `st:fm203-1:glue-charts`, the target of a lifted chart is
unchanged. The values of the extended forward function off its
open domain do not enter any compatibility condition.
-/

open Filter Set Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.WaveAtlas.GlueCharts

open Cap (Change SmoothChart)

variable {E H S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace S] {I : ModelWithCorners ℝ E H}

/-- Use every chart with smooth extensions in both directions. -/
def fromManifold [ChartedSpace H S] [IsManifold I ∞ S]
    (ha : HasChartExtensions I I (id : S → S)) : Generators I S (SmoothChart I S) where
  chart A := A.chart
  cover p := ⟨Cap.preferred ha p,mem_chart_source H p⟩
  change A B p hp hq :=
    ⟨(A.toCenter p hp).some.thenChange (B.fromCenter p hq).some hp⟩

section Lift

variable {V : Opens S} {a b : OpenPartialHomeomorph V H}

def lift (I : ModelWithCorners ℝ E H) (a : OpenPartialHomeomorph V H) :
    OpenPartialHomeomorph S H :=
  letI : Nonempty H := ⟨I.symm 0⟩
  a.lift_openEmbedding V.isOpen.isOpenEmbedding_subtypeVal

theorem lift_apply (I : ModelWithCorners ℝ E H) (a : OpenPartialHomeomorph V H) (x : V) :
    lift I a x.val = a x := by
  letI : Nonempty H := ⟨I.symm 0⟩
  exact a.lift_openEmbedding_apply V.isOpen.isOpenEmbedding_subtypeVal

theorem lift_target (I : ModelWithCorners ℝ E H) (a : OpenPartialHomeomorph V H) :
    (lift I a).target = a.target := rfl

theorem lift_source (I : ModelWithCorners ℝ E H) (a : OpenPartialHomeomorph V H) :
    (lift I a).source = Subtype.val '' a.source := rfl

theorem lift_ext (I : ModelWithCorners ℝ E H) (a : OpenPartialHomeomorph V H) (x : V) :
    (lift I a).extend I x.val = a.extend I x := congrArg I (lift_apply I a x)

theorem lift_mem {x : V} : x.val ∈ (lift I a).source ↔ x ∈ a.source := by
  rw [lift_source,Subtype.val_injective.mem_set_image]

theorem lift_transition (h : Transition I a b) : Transition I (lift I a) (lift I b) := by
  rintro _ ⟨x,hx,rfl⟩ hb
  obtain ⟨F⟩ := h x hx (lift_mem.mp hb)
  refine ⟨⟨F.domain,F.f,F.open_domain,by rw [lift_ext]; exact F.mem,F.smooth,?_,?_⟩⟩
  · rintro _ ⟨y,hy,rfl⟩ hu
    rw [lift_ext] at hu
    exact lift_mem.mpr (F.mapsTo y hy hu)
  · rintro _ ⟨y,hy,rfl⟩ hu
    rw [lift_ext] at hu
    rw [lift_ext,lift_ext]
    exact F.agrees y hy hu

end Lift

/-- Only transitions between distinct patches remain to be checked. -/
structure Cover (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S] (ι : Type*)
    (J : ι → Type*) where
  patch : ι → Opens S
  cover : ∀ p : S, ∃ i, p ∈ patch i
  charts : ∀ i, Generators I (patch i) (J i)
  cross : ∀ i j, i ≠ j → ∀ u v,
    Transition I (lift I ((charts i).chart u)) (lift I ((charts j).chart v))

namespace Cover
variable {J : ι → Type*} (A : Cover I S ι J)

def generators : Generators I S (Σ i, J i) where
  chart a := lift I ((A.charts a.1).chart a.2)
  cover p := by
    obtain ⟨i,hi⟩ := A.cover p
    obtain ⟨a,ha⟩ := (A.charts i).cover ⟨p,hi⟩
    exact ⟨⟨i,a⟩,lift_mem.mpr ha⟩
  change := by
    rintro ⟨i,u⟩ ⟨j,v⟩
    by_cases h : i = j
    · subst j
      exact lift_transition ((A.charts i).change u v)
    · exact A.cross i j h u v

theorem inclusion_extensions (i : ι) :
    letI := (A.charts i).charted
    letI := A.generators.charted
    HasChartExtensions I I (Subtype.val : A.patch i → S) := by
  letI := (A.charts i).charted
  letI := A.generators.charted
  intro p a c hp hc
  rw [extChartAt_source] at hp hc
  let α : Σ i, J i := ⟨i,(A.charts i).index a⟩
  have ha : p.val ∈ (A.generators.chart α).source := (lift_mem (I := I) (a := (A.charts i).chart ((A.charts i).index a))).mpr hp
  obtain ⟨F⟩ := A.generators.change α (A.generators.index c) p.val ha hc
  have he (x : A.patch i) : (A.generators.chart α).extend I x.val = extChartAt I a x :=
    lift_ext I ((A.charts i).chart ((A.charts i).index a)) x
  refine ⟨F.f,F.domain,F.open_domain,by rw [← he]; exact F.mem,F.smooth,?_,?_⟩
  · intro x hx hu
    rw [extChartAt_source] at hx ⊢
    rw [← he] at hu
    exact F.mapsTo _ ((lift_mem (I := I) (a := (A.charts i).chart ((A.charts i).index a))).mpr hx) hu
  · intro x hx hu
    rw [extChartAt_source] at hx
    rw [← he] at hu ⊢
    exact F.agrees _ ((lift_mem (I := I) (a := (A.charts i).chart ((A.charts i).index a))).mpr hx) hu

end Cover
end Curvature.WaveAtlas.GlueCharts
