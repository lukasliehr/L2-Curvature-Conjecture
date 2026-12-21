import Curvature.Hilbert.ControlledAtlas
import Curvature.Measure.Coarea.FoliationChart.Volume
import Curvature.Weighted.Elliptic.Comparison.Charts

/-!
# Chart volume and tensor comparison

Lemma 6.28 (`st:fm006-2:coordinate-bounds`). Both measure
inequalities hold for every set. The two completions identify
the same measurable sets. For a tensor the exponent counts only
its slots, with exponent zero on scalars.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace CoordinateBounds

local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {Λ : ℝ}
    (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hΛ : Comparison g χ χ.source Λ)

include hχ hΛ

theorem tensor {y : X} (hy : y ∈ χ.target) {r : ℕ} (T : Tensor.Field X M 0 r) :
    ‖chartComponents χ T y‖ ≤ Λ ^ ((r:ℝ)/2) * hg.tensorNorm (T (χ.symm y)) ∧
    hg.tensorNorm (T (χ.symm y)) ≤ Λ ^ ((r:ℝ)/2) * ‖chartComponents χ T y‖ := by
  obtain ⟨hl,hu⟩ := Weighted.Elliptic.tensor_comparison hg hχ hΛ
    (χ.image_source_eq_target.ge hy) T
  simp only [zero_add,Real.rpow_neg hΛ.positive.le] at hl hu
  exact ⟨(inv_mul_le_iff₀ (Real.rpow_pos_of_pos hΛ.positive _)).mp hl,hu⟩

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem volume_bounds :
    let ν := ((volumeMeasure hg).restrict χ.source).map χ
    volume.restrict χ.target ≤ ENNReal.ofReal (Λ ^ (3/2:ℝ)) • ν ∧
    ν ≤ ENNReal.ofReal (Λ ^ (3/2:ℝ)) • volume.restrict χ.target := by
  have hh (y : X) (hy : y ∈ χ.target) :
      Λ ^ (-(3/2:ℝ)) ≤ (MetricCoordinates.fromAtlas hχ).density b₀ g y ∧
      (MetricCoordinates.fromAtlas hχ).density b₀ g y ≤ Λ ^ (3/2:ℝ) := by
    rw [Harmonic.density_eq_sqrt_det hg hχ hy]
    exact hΛ.density hg hχ (χ.image_source_eq_target.ge hy)
  dsimp only [volumeMeasure]
  rw [Coarea.map_chart_volume b₀ hg hχ]
  constructor
  · have hl : ENNReal.ofReal (Λ ^ (-(3/2:ℝ))) • volume.restrict χ.target ≤
        Coarea.weightedVolume b₀ hχ g := by
      rw [← withDensity_const]
      apply withDensity_mono
      filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
      exact ENNReal.ofReal_le_ofReal (hh y hy).1
    refine le_trans ?_ (show ENNReal.ofReal (Λ ^ (3/2:ℝ)) •
      (ENNReal.ofReal (Λ ^ (-(3/2:ℝ))) • volume.restrict χ.target) ≤
      ENNReal.ofReal (Λ ^ (3/2:ℝ)) • Coarea.weightedVolume b₀ hχ g from ?_)
    · rw [smul_smul,← ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.positive.le _),
        Real.rpow_neg hΛ.positive.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos hΛ.positive _).ne',
        ENNReal.ofReal_one,one_smul]
    · intro s
      exact mul_le_mul_right (hl s) _
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem χ.open_target.measurableSet] with y hy
    exact ENNReal.ofReal_le_ofReal (hh y hy).2

theorem completed (s : Set X) :
    let ν := ((volumeMeasure hg).restrict χ.source).map χ
    let μ₀ := volume.restrict χ.target
    (NullMeasurableSet s ν ↔ NullMeasurableSet s μ₀) ∧
      μ₀.completion s ≤ ENNReal.ofReal (Λ ^ (3/2:ℝ)) * ν.completion s ∧
      ν.completion s ≤ ENNReal.ofReal (Λ ^ (3/2:ℝ)) * μ₀.completion s := by
  obtain ⟨h₁,h₂⟩ := volume_bounds hg hχ hΛ
  refine ⟨?_,?_,?_⟩
  · rw [volumeMeasure,Coarea.map_chart_volume b₀ hg hχ]
    exact Coarea.completed_coordinates_iff b₀ hg hχ _
  · rw [Measure.completion_apply,Measure.completion_apply]
    exact h₁ s
  · rw [Measure.completion_apply,Measure.completion_apply]
    exact h₂ s

end CoordinateBounds
end Curvature.Hilbert
