import Curvature.Measure.ChartDensity.Embedding

/-!
# Induced chart densities and metric volume

Part 4, Lemma 19.22 (`st:fm021-2:chart-density`), and Part 6, Proposition
30.9 (`sc:coarea:volume`). The original atlas determines the Borel measure
even when further C¹ charts are used to compute it. All measures in this
file are uncompleted. A null subset may be measured in their completions.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal Manifold

noncomputable section

namespace Curvature

section Charts

variable {d : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]
    {χ : ι → DensityChart (EuclideanSpace ℝ (Fin d)) M} {B : Set M}

/-- A chart avoids the boundary or carries it into a coordinate face.
The first alternative includes dimension zero. -/
def DensityChart.RespectsBoundary (X : DensityChart (EuclideanSpace ℝ (Fin d)) M)
    (B : Set M) : Prop :=
  X.patch B = ∅ ∨ ∃ i : Fin d, X.patch B ⊆ {y | y i = 0}

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem DensityChart.RespectsBoundary.null
    {X : DensityChart (EuclideanSpace ℝ (Fin d)) M} (h : X.RespectsBoundary B) :
    volume (X.patch B) = 0 := by
  rcases h with he | ⟨i, hi⟩
  · rw [he, measure_empty]
  · exact measure_mono_null hi (coordinate_plane_null i)

/-- Lemma 19.22. The only overlap requirement is the density law for
the derivative off the common boundary. -/
theorem chart_density (hc : ⋃ i, (χ i).target = univ)
    (hB : MeasurableSet B) (hb : ∀ i, (χ i).RespectsBoundary B)
    (h : ∀ i j, (χ i).Compatible (χ j) B) :
    ∃ μ : Measure M,
      (∀ i, μ.restrict (χ i).target = (χ i).localMeasure) ∧
      (∀ ν : Measure M, (∀ i, ν.restrict (χ i).target = (χ i).localMeasure) → ν = μ) ∧
      IsLocallyFiniteMeasure μ ∧ (∀ K, IsCompact K → μ K < ∞) ∧ SigmaFinite μ ∧ μ B = 0 := by
  have hn := fun i ↦ (hb i).null
  obtain ⟨μ, hμ, hu⟩ := DensityChart.existsUnique_measure hc hB hn h
  exact ⟨μ, hμ, hu, DensityChart.measure_properties hc hB hn hμ⟩

end Charts

namespace SmoothMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : SmoothMetric I g)

/-- Part (i) in arbitrary C¹ coordinates. -/
theorem volumeMeasure_chart (X : MetricCoordinates I M) {A : Set M} (hA : MeasurableSet A)
    (hs : A ⊆ X.target) :
    hg.volumeMeasure b A = ∫⁻ y in X.invFun '' A, ENNReal.ofReal (X.density b g y) :=
  DensityChart.measure_chart (X := X.weighted b hg) (hg.volumeMeasure_restrict b X) hA hs

/-- The single-chart integration rule in part (ii). -/
theorem lintegral_volumeMeasure (X : MetricCoordinates I M) {f : M → ℝ≥0∞}
    (hf : Measurable f) (hs : Function.support f ⊆ X.target) :
    (∫⁻ p, f p ∂hg.volumeMeasure b) =
      ∫⁻ y in X.source, f (X.toFun y) * ENNReal.ofReal (X.density b g y) :=
  DensityChart.lintegral_chart (X := X.weighted b hg) (hg.volumeMeasure_restrict b X) hf hs

/-- The countable, first-membership integration rule in part (ii). -/
theorem lintegral_volumeMeasure_cover (χ : ℕ → MetricCoordinates I M)
    (hc : ⋃ j, (χ j).target = univ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂hg.volumeMeasure b) =
      ∑' j, ∫⁻ y in (χ j).invFun '' disjointed (fun i ↦ (χ i).target) j,
        f ((χ j).toFun y) * ENNReal.ofReal ((χ j).density b g y) :=
  DensityChart.lintegral_countable_cover (fun j ↦ (χ j).weighted b hg) hc
    (fun j ↦ hg.volumeMeasure_restrict b (χ j)) hf

/-- The face in a Euclidean half-space model has zero geometric volume. -/
theorem halfSpace_volumeMeasure_boundary {d : ℕ} [NeZero d] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace d) N] [IsManifold (𝓡∂ d) 1 N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {G : BilinearField (𝓡∂ d) N} (hG : SmoothMetric (𝓡∂ d) G) :
    hG.volumeMeasure (EuclideanSpace.basisFun (Fin d) ℝ) ((𝓡∂ d).boundary N) = 0 :=
  hG.volumeMeasure_boundary _ (halfSpace_boundary_null d)

/-- Part (v). Apply to the metric from `smooth_embedded_metric`. The
preimage under inclusion is the intersection with the submanifold in its
subspace σ-algebra, with no Borel hypothesis on the ambient subset itself. -/
theorem submanifold_pushforward {N : Type*} [TopologicalSpace N] [MeasurableSpace N]
    [BorelSpace N] [SecondCountableTopology N] (S : Set N) [ChartedSpace H S]
    [IsManifold I 1 S] {h : BilinearField I S} (hh : SmoothMetric I h) :
    (∀ A : Set N, MeasurableSet A →
      (hh.volumeMeasure b).map Subtype.val A = hh.volumeMeasure b (Subtype.val ⁻¹' A)) ∧
    (S = ∅ → hh.volumeMeasure b = 0 ∧ (hh.volumeMeasure b).map Subtype.val = 0) := by
  refine ⟨fun _ hA ↦ Measure.map_apply measurable_subtype_coe hA, fun hs ↦ ?_⟩
  haveI : IsEmpty S := ⟨fun x ↦ (show S.Nonempty from ⟨x, x.property⟩).ne_empty hs⟩
  have he : hh.volumeMeasure b = 0 := Subsingleton.elim _ _
  exact ⟨he, by rw [he, Measure.map_zero]⟩

end SmoothMetric

end Curvature
