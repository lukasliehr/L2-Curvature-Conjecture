import Curvature.Green.Comparison.Basic
import Curvature.Measure.Coarea.FoliationChart.Completed

/-!
# Sharp chart comparisons for scalar norms

Part 3, `st:green:conventions` (5). Transfer the restricted weighted
measure through the inverse chart, then compare the two measures
on exactly the chosen coordinate subset. This includes measurable
sets for the completed volume. For p = ∞ the exponent is zero.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real RealInnerProductSpace
noncomputable section

namespace Curvature.Green

open Atlas
open Harmonic (X metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {E : Set M} {Λ : ℝ}


namespace Comparison

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (h : Comparison g χ E Λ) (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hE : NullMeasurableSet E (volumeMeasure hg))

include h hg hχ


theorem map_subset :
    ((Coarea.weightedVolume b₀ hχ g).restrict (χ '' E)).map χ.symm =
      (volumeMeasure hg).restrict E := by
  have hm := (Coarea.chart_symm_aemeasurable b₀ hg hχ).restrict (s := χ '' E)
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hm hA,Measure.restrict_apply₀ (hm.nullMeasurable hA),
    Measure.restrict_apply hA]
  have he : χ.symm ⁻¹' A ∩ χ '' E = χ '' (A ∩ E) := by
    ext y
    constructor
    · rintro ⟨hy,p,hp,rfl⟩
      rw [mem_preimage,χ.left_inv (h.source hp)] at hy
      exact ⟨p,⟨hy,hp⟩,rfl⟩
    · rintro ⟨p,⟨ha,hp⟩,rfl⟩
      exact ⟨by rw [mem_preimage,χ.left_inv (h.source hp)]; exact ha,mem_image_of_mem χ hp⟩
  rw [he]
  exact (Coarea.completed_chart_volume b₀ hg hχ (inter_subset_right.trans h.source)).symm

/-- Restricting the inverse chart to its source gives a measurable
embedding, so equality of extended norms does not need a separate
measurability assumption on the function. -/
theorem pullback {B : Type*} [NormedAddCommGroup B] (f : M → B) (p : ℝ≥0∞) :
    eLpNorm f p ((volumeMeasure hg).restrict E) = eLpNorm (f ∘ χ.symm) p
      ((Coarea.weightedVolume b₀ hχ g).restrict (χ '' E)) := by
  let μ := (Coarea.weightedVolume b₀ hχ g).restrict (χ '' E)
  let j := (Subtype.val : χ.target → X)
  have he : (μ.comap j).map j = μ := by
    unfold μ j
    rw [map_comap_subtype_coe χ.open_target.measurableSet,
      Measure.restrict_restrict χ.open_target.measurableSet,inter_eq_right.mpr h.target]
  have hm : AEMeasurable χ.symm ((μ.comap j).map j) :=
    he.symm ▸ (show AEMeasurable χ.symm μ from (Coarea.chart_symm_aemeasurable b₀ hg hχ).restrict)
  have hi : MeasurableEmbedding (χ.symm ∘ j) := χ.symm.isOpenEmbedding_restrict.measurableEmbedding
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe χ.open_target.measurableSet
  rw [← h.map_subset hg hχ]
  change eLpNorm f p (μ.map χ.symm) = eLpNorm (f ∘ χ.symm) p μ
  rw [← he,hm.map_map_of_aemeasurable hj.measurable.aemeasurable,hi.eLpNorm_map_measure,
    hj.eLpNorm_map_measure]
  rfl

include hE

theorem measure_bounds :
    let μ := (Coarea.weightedVolume b₀ hχ g).restrict (χ '' E)
    let ν := (volume : Measure X).restrict (χ '' E)
    let C := ENNReal.ofReal (Λ ^ (3 / 2 : ℝ))
    μ ≤ C • ν ∧ ν ≤ C • μ := by
  let c := Λ ^ (3 / 2 : ℝ)
  let d := (MetricCoordinates.fromAtlas hχ).density b₀ g
  let ν := (volume : Measure X).restrict (χ '' E)
  have hc : 0 < c := Real.rpow_pos_of_pos h.positive _
  have hm := (Coarea.completed_image_iff b₀ hg hχ h.source).mp hE
  have h₁ (y) (hy : y ∈ χ '' E) : c⁻¹ ≤ d y ∧ d y ≤ c := by
    unfold c d
    rw [Harmonic.density_eq_sqrt_det hg hχ (h.target hy),← Real.rpow_neg h.positive.le]
    exact h.density hg hχ hy
  have h₂ : ENNReal.ofReal c⁻¹ • ν ≤ ν.withDensity (fun y => ENNReal.ofReal (d y)) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem₀ hm] with y hy using ENNReal.ofReal_le_ofReal (h₁ y hy).1
  dsimp only [Coarea.weightedVolume]
  rw [restrict_withDensity',Measure.restrict_restrict_of_subset h.target]
  constructor
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem₀ hm] with y hy using ENNReal.ofReal_le_ofReal (h₁ y hy).2
  · have hh := smul_le_smul_left (ENNReal.ofReal c) h₂
    rwa [ENNReal.ofReal_inv_of_pos hc,← mul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,one_smul] at hh

omit hg hχ hE [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
private theorem factor (p : ℝ≥0∞) :
    ENNReal.ofReal (Λ ^ (3 / 2 : ℝ)) ^ (1 / p).toReal =
      ENNReal.ofReal (Λ ^ (3 / (2 * p.toReal))) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h.positive _),
    ← Real.rpow_mul h.positive.le,ENNReal.toReal_div,ENNReal.toReal_one,← div_div,
    one_div,← div_eq_mul_inv]

theorem scalar {B : Type*} [NormedAddCommGroup B] (f : M → B) (p : ℝ≥0∞) :
    let C := ENNReal.ofReal (Λ ^ (3 / (2 * p.toReal)))
    eLpNorm f p ((volumeMeasure hg).restrict E) ≤
      C * eLpNorm (f ∘ χ.symm) p (volume.restrict (χ '' E)) ∧
    eLpNorm (f ∘ χ.symm) p (volume.restrict (χ '' E)) ≤
      C * eLpNorm f p ((volumeMeasure hg).restrict E) := by
  rw [h.pullback hg hχ,← h.factor]
  obtain ⟨hu,hl⟩ := h.measure_bounds hg hχ hE
  exact ⟨(eLpNorm_mono_measure _ hu).trans (eLpNorm_smul_measure_le _ _ _ _),
    (eLpNorm_mono_measure _ hl).trans (eLpNorm_smul_measure_le _ _ _ _)⟩

theorem scalar_top {B : Type*} [NormedAddCommGroup B] (f : M → B) :
    eLpNorm f ⊤ ((volumeMeasure hg).restrict E) =
      eLpNorm (f ∘ χ.symm) ⊤ (volume.restrict (χ '' E)) := by
  have H := h.scalar hg hχ hE f ⊤
  simp at H
  exact le_antisymm H.1 H.2

end Comparison

end Curvature.Green
