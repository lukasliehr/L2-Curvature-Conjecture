import Curvature.Bel.GraphInput.Transport.Patch

/-!
# Transport from the induced graph measure to spatial coordinates

Lemma 19.43 (`st:fd021-1:graph-input`). Cover the compact input by
finitely many patches and remove each processed patch from the later
ones. Spatial projection is globally injective on the prescribed graph.
No local inverse of the projection or global finiteness of the integral
is needed.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.Bel.GraphInput

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P)

local notation "I" => R.graph.I
local notation "I₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Γ" => R.graph.points
local notation "j" => (Subtype.val : Γ → ChartPoint)
local notation "D₀" => A.data.face c.graph
local notation "μ" => R.graph.spacelike.toSmoothMetric.volumeMeasure e

private theorem compact_patches {X Y α : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {ρ : Measure Y}
    {B : Set X} (hk : IsCompact B) (hm : MeasurableSet B)
    (V : α → Set X) (ho : ∀ i, IsOpen (V i)) (hc : B ⊆ ⋃ i, V i)
    {r : X → Y} (hr : Function.Injective r) {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (h : ∀ i E, MeasurableSet E → E ⊆ B → E ⊆ V i →
      MeasurableSet (r '' E) ∧ (∫⁻ x in E, f x ∂ν) = ∫⁻ y in r '' E, g y ∂ρ) :
    (∫⁻ x in B, f x ∂ν) = ∫⁻ y in r '' B, g y ∂ρ := by
  classical
  obtain ⟨J,hJ⟩ := hk.elim_finite_subcover V ho hc
  suffices hs : ∀ L : Finset α, ∀ D, MeasurableSet D → D ⊆ B → D ⊆ ⋃ i ∈ L, V i →
      (∫⁻ x in D, f x ∂ν) = ∫⁻ y in r '' D, g y ∂ρ from hs J B hm Subset.rfl hJ
  intro L
  induction L using Finset.induction_on with
  | empty =>
    intro D _ _ hD
    have he : D = ∅ := by simpa using hD
    simp [he]
  | @insert i L _ ih =>
    intro D hd hs hD
    have ht := hd.inter (ho i).measurableSet
    obtain ⟨hi,he⟩ := h i (D ∩ V i) ht (inter_subset_left.trans hs) inter_subset_right
    have hl : D \ V i ⊆ ⋃ k ∈ L, V k := by
      intro x hx
      obtain ⟨k,hk,hx'⟩ := mem_iUnion₂.mp (hD hx.1)
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact (hx.2 hx').elim
      exact mem_iUnion₂.mpr ⟨k,hk,hx'⟩
    have hb := ih _ (hd.diff (ho i).measurableSet) (sdiff_subset.trans hs) hl
    have hu : (D \ V i) ∪ (D ∩ V i) = D := sdiff_union_inter _ _
    rw [← hu,image_union,lintegral_union ht disjoint_sdiff_inter,
      lintegral_union hi (disjoint_image_of_injective hr disjoint_sdiff_inter),hb,he]

/-- Pull the extended nonnegative flux back to the actual section
and project each weighted piece to the spatial graph of the cut. -/
theorem transport (hP : ChartSmooth R.O P) (H : PatchIdentity A) :
    (∫⁻ p in D₀, ENNReal.ofReal (P p (R.T₀ p)) ∂R.graph.measure) =
      ∫⁻ y in Prod.snd '' D₀, ENNReal.ofReal
        (max (A.data.action c.graph A.V (R.height y,y)) 0) := by
  rw [Region.Graph.measure,
    Measure.restrict_map measurable_subtype_coe (A.data.compact_face c.graph).measurableSet,
    (MeasurableEmbedding.subtype_coe (graph_measurable R)).lintegral_map,
    ← projection_face A]
  let C (p : Γ) := MetricCoordinates.preferred I p
  let V (p) := (C p).target
  change (∫⁻ p in face A, initialFlux R P p ∂μ) =
    ∫⁻ y in projection R '' face A, coordinateFlux A y
  refine compact_patches (compact_face A) (measurable_face A) V
    (fun p => (C p).target_open) (fun p _ => mem_iUnion.mpr ⟨p,mem_extChartAt_source _⟩)
    (projection_injective R) ?_
  intro p E hm hf hs
  exact ⟨projection_measurable R (C p) hm hs,transport_patch A hP H (C p) hm hf hs⟩

end Curvature.Bel.GraphInput
