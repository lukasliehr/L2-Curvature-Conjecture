import Curvature.Measure.ChartDensity.Glue
import Curvature.Measure.ChartDensity.LocalMeasure
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Compatibility of weighted measures on chart overlaps

Part 4, Lemma 19.22 (`st:fm021-2:chart-density`). We discard a specified
null boundary before substitution. The chart transition needs only a
within-domain derivative at the remaining points. All open charts in
the original cover, including those omitted from the countable subcover,
prescribe the same global measure on their images.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.DensityChart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    {X Y : DensityChart E M} {B : Set M}

/-- The overlap law away from the boundary. The differential is computed
in coordinates on the source chart. -/
def Compatible (X Y : DensityChart E M) (B : Set M) : Prop :=
  ∀ y ∈ X.source, X.toFun y ∈ Y.target → X.toFun y ∉ B →
    ∃ L : E →L[ℝ] E, HasFDerivWithinAt (Y.invFun ∘ X.toFun) L X.source y ∧
      X.weight y = Y.weight (Y.invFun (X.toFun y)) * |L.det|

theorem localMeasure_boundary (hB : MeasurableSet B) (h : volume (X.patch B) = 0) :
    X.localMeasure B = 0 := by
  rw [X.localMeasure_apply hB, Measure.restrict_eq_zero.mpr h, lintegral_zero_measure]

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace M] [BorelSpace M] in
theorem transition_bijOn {A : Set M} (hX : A ⊆ X.target) (hY : A ⊆ Y.target) :
    BijOn (Y.invFun ∘ X.toFun) (X.patch A) (Y.patch A) := by
  have hm (x) (hx : x ∈ X.patch A) : (Y.invFun ∘ X.toFun) x ∈ Y.patch A := by
    have h := hY hx.2
    refine ⟨Y.map_target' h, ?_⟩
    change Y.toFun (Y.invFun (X.toFun x)) ∈ A
    rw [Y.right_inv' h]
    exact hx.2
  refine ⟨hm, ?_, ?_⟩
  · intro x hx z hz he
    exact X.toPartialEquiv.injOn hx.1 hz.1
      (Y.toPartialEquiv.symm.injOn (hY hx.2) (hY hz.2) he)
  · intro y hy
    have h := hX hy.2
    refine ⟨X.invFun (Y.toFun y), ⟨X.map_target' h, ?_⟩, ?_⟩
    · change X.toFun (X.invFun (Y.toFun y)) ∈ A
      rw [X.right_inv' h]
      exact hy.2
    · simp only [Function.comp_apply, X.right_inv' h, Y.left_inv' hy.1]

/-- On an interior Borel patch the transition carries the entire patch
bijectively and transports the density by its absolute determinant. -/
theorem Compatible.interior_patch (h : Compatible X Y B) {A : Set M}
    (hA : MeasurableSet A) (hX : A ⊆ X.target) (hY : A ⊆ Y.target) (hB : Disjoint A B) :
    X.localMeasure A = Y.localMeasure A := by
  let P := Y.invFun ∘ X.toFun
  have he (y) (hy : y ∈ X.patch A) := h y hy.1 (hY hy.2) (disjoint_left.mp hB hy.2)
  choose! L hL hw using he
  have hD (y) (hy : y ∈ X.patch A) : HasFDerivWithinAt P (L y) (X.patch A) y :=
    (hL y hy).mono inter_subset_left
  have hp := transition_bijOn hX hY
  rw [X.localMeasure_apply hA, Y.localMeasure_apply hA, ← hp.image_eq,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (X.patch_measurable hA) hD hp.injOn]
  refine setLIntegral_congr_fun (X.patch_measurable hA) fun y hy ↦ ?_
  simp only [hw y hy, mul_comm (Y.weight _), ENNReal.ofReal_mul (abs_nonneg _), P,
    Function.comp_apply]

theorem Compatible.overlap (h : Compatible X Y B) (hB : MeasurableSet B)
    (hx : volume (X.patch B) = 0) (hy : volume (Y.patch B) = 0)
    {A : Set M} (hA : MeasurableSet A) (hX : A ⊆ X.target) (hY : A ⊆ Y.target) :
    X.localMeasure A = Y.localMeasure A := by
  rw [← measure_sdiff_null (localMeasure_boundary hB hx) (s := A),
    ← measure_sdiff_null (localMeasure_boundary hB hy) (s := A)]
  exact h.interior_patch (hA.diff hB) (sdiff_subset.trans hX) (sdiff_subset.trans hY)
    disjoint_sdiff_left

omit [BorelSpace M] in
theorem measure_apply_of_restrict {μ : Measure M}
    (hμ : μ.restrict X.target = X.localMeasure)
    {A : Set M} (hA : MeasurableSet A) (hs : A ⊆ X.target) :
    μ A = X.localMeasure A := by
  rw [← hμ, Measure.restrict_apply hA, inter_eq_left.mpr hs]

theorem restrict_of_measure_apply {μ : Measure M}
    (h : ∀ A, MeasurableSet A → A ⊆ X.target → μ A = X.localMeasure A) :
    μ.restrict X.target = X.localMeasure := by
  calc
    _ = X.localMeasure.restrict X.target := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      exact h _ (hA.inter X.target_open.measurableSet) inter_subset_right
    _ = _ := X.restrict_localMeasure

variable [SecondCountableTopology M] {χ : ι → DensityChart E M}

/-- The chart formula alone determines the measure. -/
theorem unique_measure (hc : ⋃ i, (χ i).target = univ) {μ ν : Measure M}
    (hμ : ∀ i, μ.restrict (χ i).target = (χ i).localMeasure)
    (hν : ∀ i, ν.restrict (χ i).target = (χ i).localMeasure) : μ = ν :=
  measure_ext_of_open_cover (fun i ↦ (χ i).target_open) hc fun i _ hA hAi ↦
    (measure_apply_of_restrict (hμ i) hA hAi).trans (measure_apply_of_restrict (hν i) hA hAi).symm

/-- Existence and uniqueness for arbitrary compatible chart families. -/
theorem existsUnique_measure (hc : ⋃ i, (χ i).target = univ)
    (hB : MeasurableSet B) (hn : ∀ i, volume ((χ i).patch B) = 0)
    (h : ∀ i j, Compatible (χ i) (χ j) B) :
    ∃! μ : Measure M, ∀ i, μ.restrict (χ i).target = (χ i).localMeasure := by
  obtain ⟨μ, hμ, _⟩ := glue_open_measures (fun i ↦ (χ i).target_open) hc
    (fun i ↦ (χ i).localMeasure) (fun i j _ ↦ (h i j).overlap hB (hn i) (hn j))
  have hr (i) := restrict_of_measure_apply (hμ i)
  exact ⟨μ, hr, fun _ hν ↦ unique_measure hc hν hr⟩

/-- Local finiteness, compact finiteness, σ-finiteness and nullity
of the boundary, for any measure with the specified chart values. -/
theorem measure_properties (hc : ⋃ i, (χ i).target = univ)
    (hB : MeasurableSet B) (hn : ∀ i, volume ((χ i).patch B) = 0)
    {μ : Measure M} (hμ : ∀ i, μ.restrict (χ i).target = (χ i).localMeasure) :
    IsLocallyFiniteMeasure μ ∧ (∀ K, IsCompact K → μ K < ∞) ∧ SigmaFinite μ ∧ μ B = 0 := by
  haveI hl : IsLocallyFiniteMeasure μ := by
    refine ⟨fun p ↦ ?_⟩
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc p
    obtain ⟨V, hv, ho, hs, hlt⟩ := (χ i).finite_neighborhood hi
    exact ⟨V, hv, (measure_apply_of_restrict (hμ i) ho.measurableSet hs).trans_lt hlt⟩
  refine ⟨hl, fun _ hk ↦ hk.measure_lt_top, inferInstance, ?_⟩
  apply measure_zero_of_open_cover (fun i ↦ (χ i).target_open) hc
  intro i
  rw [inter_comm, ← Measure.restrict_apply hB, hμ i]
  exact localMeasure_boundary hB (hn i)

end Curvature.DensityChart
