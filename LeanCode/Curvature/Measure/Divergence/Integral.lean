import Curvature.Measure.ChartDensity
import Curvature.Geometry.AtlasConnection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Signed integrals in arbitrary smooth charts

Part 2, Lemma 10.54 (`st:geometry:divergence-lemma`). Compare to the global
metric measure on the actual support. The chart weight needs regularity
only on the valid parameters. Its arbitrary extension need not be Borel.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace Curvature

section Local

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

theorem DensityChart.map_restricted_density (X : DensityChart E M) :
    ((volume.restrict X.source).withDensity
      (fun y ↦ ENNReal.ofReal (X.weight y))).map X.toFun = X.localMeasure := by
  have hx := X.parametrization_cont.aemeasurable (μ := volume) X.source_measurable
  have hw := hx.mono_ac (withDensity_absolutelyContinuous _
    (fun y ↦ ENNReal.ofReal (X.weight y)))
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hw hA, withDensity_apply₀ _
    (hx.nullMeasurableSet_preimage hA), Measure.restrict_restrict₀
    (hx.nullMeasurableSet_preimage hA), inter_comm, X.localMeasure_apply hA]
  rfl

theorem DensityChart.integral_chart {X : DensityChart E M} {μ : Measure M}
    (hμ : μ.restrict X.target = X.localMeasure) {f : M → ℝ} (hf : Integrable f μ)
    (hs : Function.support f ⊆ X.target) :
    IntegrableOn (fun y ↦ f (X.toFun y) * X.weight y) X.source ∧
    (∫ y in X.source, f (X.toFun y) * X.weight y) = ∫ p, f p ∂μ := by
  let ν := volume.restrict X.source
  let w := fun y ↦ ENNReal.ofReal (X.weight y)
  have hw : AEMeasurable w ν :=
    (X.weight_cont.aemeasurable X.source_measurable).ennreal_ofReal
  have ht : ∀ᵐ y ∂ν, w y < (⊤ : ℝ≥0∞) := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hx : AEMeasurable X.toFun (ν.withDensity w) :=
    (X.parametrization_cont.aemeasurable X.source_measurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have he : (fun y ↦ (w y).toReal • f (X.toFun y)) =ᵐ[ν]
      (fun y ↦ f (X.toFun y) * X.weight y) := by
    filter_upwards [ae_restrict_mem X.source_measurable] with y hy
    rw [smul_eq_mul, show (w y).toReal = _ from ENNReal.toReal_ofReal (X.weight_pos y hy).le,
      mul_comm]
  have hmap : (ν.withDensity w).map X.toFun = μ.restrict X.target :=
    X.map_restricted_density.trans hμ.symm
  have hi : Integrable f ((ν.withDensity w).map X.toFun) := by
    rw [hmap]
    exact hf.restrict
  refine ⟨((integrable_withDensity_iff_integrable_smul₀' hw ht).mp
    (hi.comp_aemeasurable hx)).congr he, ?_⟩
  have hm := integral_map hx hi.aestronglyMeasurable
  rw [hmap, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx ↦ not_ne_iff.mp (mt (@hs x) hx)),
    integral_withDensity_eq_integral_toReal_smul₀ hw ht] at hm
  exact (integral_congr_ae he.symm).trans hm.symm

end Local

section Atlas

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {χ : OpenPartialHomeomorph M E} {g : BilinearField 𝓘(ℝ, E) M}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

def MetricCoordinates.fromAtlas (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) :
    MetricCoordinates 𝓘(ℝ, E) M :=
  MetricCoordinates.ofOpen χ.symm
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).of_le (by simp))
    ((contMDiffOn_of_mem_maximalAtlas hχ).of_le (by simp))

omit [MeasurableSpace E] [BorelSpace E] [IsManifold 𝓘(ℝ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem MetricCoordinates.fromAtlas_form (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    (g : BilinearField 𝓘(ℝ, E) M) {y : E} (hy : y ∈ χ.target) :
    (MetricCoordinates.fromAtlas hχ).form g y = Atlas.coefficients χ g y := by
  have he : (MetricCoordinates.fromAtlas hχ).paramD y =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm y := mfderivWithin_of_mem_nhds (χ.open_target.mem_nhds hy)
  rw [MetricCoordinates.form, he]
  rfl

theorem SmoothMetric.integral_chart (hg : SmoothMetric 𝓘(ℝ, E) g)
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) {f : M → ℝ}
    (hf : Integrable f (hg.volumeMeasure b)) (hs : Function.support f ⊆ χ.source) :
    IntegrableOn (fun y ↦ f (χ.symm y) * metricDensity b (Atlas.coefficients χ g y)) χ.target ∧
    (∫ y in χ.target, f (χ.symm y) * metricDensity b (Atlas.coefficients χ g y)) =
      ∫ p, f p ∂hg.volumeMeasure b := by
  let X := MetricCoordinates.fromAtlas hχ
  obtain ⟨hi, he⟩ := DensityChart.integral_chart (X := X.weighted b hg)
    (hg.volumeMeasure_restrict b X) hf hs
  have heq : EqOn (fun y ↦ f (χ.symm y) * X.density b g y)
      (fun y ↦ f (χ.symm y) * metricDensity b (Atlas.coefficients χ g y)) χ.target := by
    intro y hy
    exact congrArg (fun B ↦ f (χ.symm y) * metricDensity b B)
      (MetricCoordinates.fromAtlas_form hχ g hy)
  exact ⟨hi.congr_fun heq χ.open_target.measurableSet,
    (setIntegral_congr_fun χ.open_target.measurableSet heq.symm).trans he⟩

end Atlas

end Curvature
