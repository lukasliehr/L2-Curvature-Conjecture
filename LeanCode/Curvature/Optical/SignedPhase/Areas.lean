import Curvature.Measure.Coarea.Signed
import Curvature.Optical.ShortNull.Slab.Measure

/-!
# The measures of a signed phase in short null charts

For `st:fd149-2:faces` and `st:fd149-2:chart`. The induced area of the sections of a level and the
measure `n dt dA` of the level are those of `st:short-null:setting` (2) for every short null slab
which charts the level over a time interval. They have the densities `ρ` and `nρ` in the chart.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Coarea.SignedPhase

open Optical.ShortNull (Slab Strip)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ} {σ : ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] {j : ∀ r, P r → M} [∀ r, MeasurableSpace (P r)]
    [∀ r, BorelSpace (P r)] [∀ r, SecondCountableTopology (P r)] [MeasurableSpace M] [BorelSpace M]
    (h : SignedPhase (V := V) I g J t P j σ u) {r s c C : ℝ} (S : Slab I g t r s C)
    (hc : S.carrier = {p | u p = c ∧ t p ∈ Icc r s}) (hJ : Icc r s ⊆ J.carrier)

include hc hJ in
/-- The induced area of a section of the level is the area of the chart. -/
theorem sectionArea_chart {τ : ℝ} (hτ : τ ∈ Icc r s) : h.sectionArea τ c = S.areaAt τ := by
  let ρ : J := ⟨τ,hJ hτ⟩
  letI := (h.null.embedded ρ (-σ * c)).charted
  letI := (h.null.embedded ρ (-σ * c)).manifold
  have hr : range (h.null.sectionInclusion ρ (-σ * c)) = S.cross τ := by
    rw [h.null.section_range]
    ext p
    have hp : p ∈ S.carrier ↔ u p = c ∧ t p ∈ Icc r s := Set.ext_iff.mp hc p
    have hl : u p = c ↔ oriented σ u p = -σ * c := Set.ext_iff.mp (h.level c) p
    constructor
    · rintro ⟨ht,hu⟩
      exact ⟨hp.mpr ⟨hl.mpr hu,(show t p = τ from ht) ▸ hτ⟩,ht⟩
    · rintro ⟨hS,ht⟩
      exact ⟨ht,hl.mp (hp.mp hS).1⟩
  rw [S.areaAt_eq hτ]
  exact (h.null.sectionMeasure_eq ρ (-σ * c)).trans ((S.chart hτ).area_realization
    (h.null.section_smooth ρ _) (h.null.section_embedding ρ _) hr (h.null.section_injective ρ _)
      (h.null.section_metric ρ _).toSmoothMetric _).symm

/-- The area of the section at time `τ` is carried by the leaf at time `τ`. -/
theorem sectionArea_time (τ : ℝ) : ∀ᵐ p ∂h.sectionArea τ c, t p = τ := by
  have hm : MeasurableSet {p | t p = τ} :=
    (isClosed_eq h.clock.continuous continuous_const).measurableSet
  by_cases hτ : τ ∈ J.carrier
  · let ρ : J := ⟨τ,hτ⟩
    letI := (h.null.embedded ρ (-σ * c)).charted
    change ∀ᵐ p ∂h.null.sectionMeasure τ (-σ * c), t p = τ
    rw [h.null.sectionMeasure_eq ρ (-σ * c),
      ae_map_iff (h.null.section_smooth ρ _).continuous.measurable.aemeasurable hm]
    exact Eventually.of_forall fun x => h.toTemporalSlab.level ρ x.val
  · change ∀ᵐ p ∂h.null.sectionMeasure τ (-σ * c), t p = τ
    rw [h.null.section_outside hτ]
    exact ae_zero.le (mem_bot)

include hc hJ in
/-- The measure `n dt dA` of the level over the time interval is the measure of the chart. -/
theorem face_chart [SecondCountableTopology M] :
    (h.face c).restrict (t ⁻¹' Icc r s) = S.nullMeasure := by
  have hm : MeasurableSet (t ⁻¹' Icc r s) := h.clock.continuous.measurable measurableSet_Icc
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [← lintegral_indicator hm,h.lintegral_face c (hf.indicator hm),S.lintegral_null_sections hf]
  let G : ℝ → ℝ≥0∞ := fun τ => ∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.sectionArea τ c
  have hG (τ : ℝ) : ∫⁻ p, (t ⁻¹' Icc r s).indicator f p * ENNReal.ofReal (lapse I g t p)
      ∂h.sectionArea τ c = (Icc r s).indicator G τ := by
    have hi (p : M) (hp : t p = τ) : p ∈ t ⁻¹' Icc r s ↔ τ ∈ Icc r s := by
      rw [← hp]
      exact Iff.rfl
    by_cases hτ : τ ∈ Icc r s
    · rw [indicator_of_mem hτ]
      refine lintegral_congr_ae ((h.sectionArea_time τ).mono fun p hp => ?_)
      change _ * _ = _ * _
      rw [indicator_of_mem ((hi p hp).mpr hτ)]
    · rw [indicator_of_notMem hτ]
      refine (lintegral_congr_ae ((h.sectionArea_time τ).mono fun p hp => ?_)).trans lintegral_zero
      rw [indicator_of_notMem fun hq => hτ ((hi p hp).mp hq),zero_mul]
  rw [lintegral_congr hG,lintegral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hJ]
  refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
  change ∫⁻ p, f p * ENNReal.ofReal (lapse I g t p) ∂h.sectionArea τ c = _
  rw [h.sectionArea_chart S hc hJ hτ]
  exact lintegral_congr fun p => mul_comm _ _

end Curvature.Coarea.SignedPhase
