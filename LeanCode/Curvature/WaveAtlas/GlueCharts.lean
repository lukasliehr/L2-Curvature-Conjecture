import Curvature.WaveAtlas.GlueCharts.Tensors
import Curvature.WaveAtlas.GlueCharts.Metrics

/-!
# Gluing charts and tensors on an open cover

Lemma `st:fm203-1:glue-charts`. Use the original local manifold
structures and all their preferred charts. The extension-maximal
atlas is `Generators.complete`. For arbitrary generating charts the
tensor theorem is `Generators.glue`. The open-cover version below
takes actual tensors on the open subtypes, including all upper and
lower slots, and returns a unique regular tensor with their local
components. For the common metric on a product use `lorentzian`.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.WaveAtlas.GlueCharts

open Cap (Ambient Change)

variable {E H S ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace S] {I : ModelWithCorners ℝ E H}

/-- The original choice of charts suffices for the tensor regularity
test in the coarea conventions. -/
def preferred [ChartedSpace H S] (ha : HasChartExtensions I I (id : S → S)) :
    Generators I S S where
  chart := chartAt H
  cover p := ⟨p,mem_chart_source _ _⟩
  change a c p hp hc := by
    obtain ⟨f,U,h⟩ := ha p a c (by rwa [extChartAt_source])
      (by change p ∈ (extChartAt I c).source; rwa [extChartAt_source])
    exact ⟨Cap.preferredChange h⟩

variable (U : ι → Opens S) [∀ i, ChartedSpace H (U i)]
    (hc : ∀ p : S, ∃ i, p ∈ U i)
    (ha : ∀ i, HasChartExtensions I I (id : U i → U i))
    (ht : ∀ i j, i ≠ j → ∀ (u : U i) (v : U j),
      Transition I (lift I (chartAt H u)) (lift I (chartAt H v)))

def unionAtlas : Generators I S (Σ i, U i) :=
  (Cover.mk U hc (fun i => preferred (ha i)) ht).generators

theorem inclusion (i : ι) :
    letI := (unionAtlas U hc ha ht).charted
    HasChartExtensions I I (Subtype.val : U i → S) := by
  let A := unionAtlas U hc ha ht
  letI := A.charted
  intro p a c hp hb
  rw [extChartAt_source] at hp hb
  let α : Σ i, U i := ⟨i,a⟩
  have hm (x : U i) (hx : x ∈ (chartAt H a).source) : x.val ∈ (A.chart α).source :=
    (lift_mem (I := I) (a := chartAt H a)).mpr hx
  obtain ⟨F⟩ := A.change α (A.index c) p.val (hm p hp) hb
  have he (x : U i) : (A.chart α).extend I x.val = extChartAt I a x :=
    lift_ext I (chartAt H a) x
  refine ⟨F.f,F.domain,F.open_domain,by rw [← he]; exact F.mem,F.smooth,?_,?_⟩
  · intro x hx hu
    rw [extChartAt_source] at hx ⊢
    rw [← he] at hu
    exact F.mapsTo _ (hm x hx) hu
  · intro x hx hu
    rw [extChartAt_source] at hx
    rw [← he] at hu ⊢
    exact F.agrees _ (hm x hx) hu

variable [Fintype κ] [DecidableEq κ] (b : Basis κ ℝ E)
    {r s : ℕ} {k : ℕ∞ω} (F : ∀ i, Ambient I (U i) r s)

def arrays (a : Σ i, U i) (x : E) : Tensor.Entries κ r s :=
  Matrix.of fun u v => Coarea.tensorEntry I b (F a.1) a.2 u v x

theorem regular_arrays (hF : ∀ i, Coarea.RegularTensor I b k (F i)) :
    (unionAtlas U hc ha ht).Regular (arrays U b F) k := by
  rintro ⟨i,a⟩ x hx u v
  have he : (((unionAtlas U hc ha ht).chart ⟨i,a⟩).extend I).target =
      (extChartAt I a).target := by
    rw [OpenPartialHomeomorph.extend_target,extChartAt_target]
    rfl
  rw [he] at hx ⊢
  exact hF i a x hx u v

theorem glue [FiniteDimensional ℝ E]
    (hF : ∀ i, Coarea.RegularTensor I b k (F i))
    (he : (unionAtlas U hc ha ht).Consistent b (arrays U b F)) :
    letI := (unionAtlas U hc ha ht).charted
    ∃! G : Ambient I S r s, Coarea.RegularTensor I b k G ∧
      (unionAtlas U hc ha ht).Represents b (arrays U b F) G :=
  (unionAtlas U hc ha ht).glue b _ (regular_arrays U hc ha ht b F hF) he

end Curvature.WaveAtlas.GlueCharts
