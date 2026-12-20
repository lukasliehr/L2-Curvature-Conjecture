import Curvature.Measure.ChartDensity.Overlap

/-!
# Single-chart and countable atlas integration

Part 6, Proposition 30.9 (`sc:coarea:volume`), parts (i) and (ii).
The Jacobian is included in each weight. The countable formula integrates
on the sets of first membership, also for functions taking infinite values.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature.DensityChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {X : DensityChart E M} {μ : Measure M} {f : M → ℝ≥0∞}

/-- Evaluation on a Borel patch in coordinates. -/
theorem measure_chart (hμ : μ.restrict X.target = X.localMeasure)
    {A : Set M} (hA : MeasurableSet A) (hs : A ⊆ X.target) :
    μ A = ∫⁻ y in X.invFun '' A, ENNReal.ofReal (X.weight y) := by
  rw [measure_apply_of_restrict hμ hA hs, X.localMeasure_apply hA, X.patch_eq_image hs]

/-- Pull a nonnegative Borel integrand restricted to one patch back to
the image of that patch in coordinate space. -/
theorem lintegral_patch (hμ : μ.restrict X.target = X.localMeasure)
    (hf : Measurable f) {A : Set M} (hA : MeasurableSet A) (hs : A ⊆ X.target) :
    (∫⁻ p in A, f p ∂μ) =
      ∫⁻ y in X.invFun '' A, f (X.toFun y) * ENNReal.ofReal (X.weight y) := by
  rw [← Measure.restrict_restrict_of_subset hs, hμ, ← lintegral_indicator hA,
    X.lintegral_localMeasure (hf.indicator hA), ← X.patch_eq_image hs]
  let g := fun y ↦ f (X.toFun y) * ENNReal.ofReal (X.weight y)
  calc
    _ = ∫⁻ y in X.source, (X.patch A).indicator g y := by
      refine setLIntegral_congr_fun X.source_measurable fun y hy ↦ ?_
      by_cases h : X.toFun y ∈ A <;> simp [g, patch, hy, h, Set.indicator]
    _ = _ := by
      rw [lintegral_indicator (X.patch_measurable hA), Measure.restrict_restrict
        (X.patch_measurable hA), inter_eq_left.mpr (show X.patch A ⊆ X.source from inter_subset_left)]

/-- The formula on one entire chart for a function zero off its image. -/
theorem lintegral_chart (hμ : μ.restrict X.target = X.localMeasure)
    (hf : Measurable f) (hs : Function.support f ⊆ X.target) :
    (∫⁻ p, f p ∂μ) =
      ∫⁻ y in X.source, f (X.toFun y) * ENNReal.ofReal (X.weight y) := by
  rw [← X.lintegral_localMeasure hf, ← hμ, ← lintegral_indicator X.target_open.measurableSet]
  exact lintegral_congr fun p ↦ by
    by_cases h : p ∈ X.target
    · exact (indicator_of_mem h f).symm
    · exact (not_ne_iff.mp (mt (@hs p) h)).trans (indicator_of_notMem h f).symm

/-- Countable partition formula for any enumerated covering. -/
theorem lintegral_countable_cover (χ : ℕ → DensityChart E M)
    (hc : ⋃ j, (χ j).target = univ)
    (hμ : ∀ j, μ.restrict (χ j).target = (χ j).localMeasure) (hf : Measurable f) :
    (∫⁻ p, f p ∂μ) =
      ∑' j, ∫⁻ y in (χ j).invFun '' disjointed (fun i ↦ (χ i).target) j,
        f ((χ j).toFun y) * ENNReal.ofReal ((χ j).weight y) := by
  let U := fun i ↦ (χ i).target
  have hm := MeasurableSet.disjointed (f := U) (fun i ↦ (χ i).target_open.measurableSet)
  have he := Measure.restrict_iUnion (μ := μ) (disjoint_disjointed U) hm
  rw [iUnion_disjointed, show ⋃ i, U i = univ from hc, Measure.restrict_univ] at he
  rw [he, lintegral_sum_measure]
  exact tsum_congr fun j ↦ lintegral_patch (hμ j) hf (hm j) (disjointed_subset U j)

end Curvature.DensityChart
