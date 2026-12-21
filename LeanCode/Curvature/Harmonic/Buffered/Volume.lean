import Curvature.Harmonic.Buffered.Pointwise
import Curvature.Green.Comparison.Norm

/-!
# Tensor sizes on a buffered chart

For `st:fd036-1:buffered-chart-bounds` compare the array length
first, then transfer the scalar norm with the volume density in
the same chart. All estimates are in extended nonnegative reals.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Buffered

open RicciCoordinates (Mat Γ)
open Sobolev (axis Gradient)
open Extension.Ball.Density (D₁ D₂)
open DivCurl (arrayNorm arrayNorm_contract)

open Atlas (coefficients coordinateBasis)
local notation "I" => 𝓘(ℝ, X)
local notation "b₀" => Initial.basis
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g k : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X} {ε r : ℝ}
    (hχ : χ ∈ maximalAtlas I ∞ M)
    (hk : Atlas.SmoothEntries b₀ k) {y : X}

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (hg : IsRiemannian I g) (hc : Comparison g χ 2) {U : Set X}

include hχ hg hc

theorem coordinate_size {B : Type*} [NormedAddCommGroup B] {A : X → B} {f : M → ℝ}
    (hU : MeasurableSet U) (hs : U ⊆ χ.target) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ x ∈ χ.target, ‖A x‖ ≤ C * f (χ.symm x)) (q : ℝ≥0∞) :
    eLpNorm A q (volume.restrict U) ≤
      ENNReal.ofReal (C * 2 ^ (3 / (2 * q.toReal))) * eLpNorm f q (volumeMeasure hg) := by
  have hh : Green.Comparison g χ χ.source 2 := by
    refine ⟨Subset.rfl,by norm_num,?_⟩
    rw [χ.image_source_eq_target]
    exact hc
  have hi := (hh.scalar hg hχ χ.open_source.measurableSet.nullMeasurableSet f q).2
  rw [χ.image_source_eq_target] at hi
  have ho : ∀ᵐ x ∂volume.restrict U, ‖A x‖ ≤ C * ‖(f ∘ χ.symm) x‖ := by
    filter_upwards [ae_restrict_mem hU] with x hx
    exact (he _ (hs hx)).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  rw [ENNReal.ofReal_mul hC,mul_assoc]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ho q).trans
    (mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)).trans
      (hi.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _))) _)

theorem form_size (hU : MeasurableSet U) (hs : U ⊆ χ.target) (k : BilinearField I M) :
    eLpNorm (metricMatrix χ k) 4 (volume.restrict U) ≤
      ENNReal.ofReal (2 ^ (11/8:ℝ)) *
        eLpNorm (fun z => hg.tensorNorm (Tensor.ofFormField k z)) 4 (volumeMeasure hg) := by
  have he : (2:ℝ) * 2 ^ (3 / (2 * (4:ℝ≥0∞).toReal)) = 2 ^ (11/8:ℝ) := by
    rw [mul_comm,← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  rw [← he]
  exact coordinate_size hχ hg hc hU hs (by norm_num : (0:ℝ) ≤ 2) (fun _ hx => form_le hχ hg hc k hx) 4

theorem derivative_size (hU : MeasurableSet U) (hs : U ⊆ χ.target) (F : Tensor.Field X M 0 3) :
    eLpNorm (entries χ F) 2 (volume.restrict U) ≤
      ENNReal.ofReal (2 ^ (9/4:ℝ)) * eLpNorm (fun z => hg.tensorNorm (F z)) 2 (volumeMeasure hg) := by
  have he : (2:ℝ) ^ (3/2:ℝ) * 2 ^ (3 / (2 * (2:ℝ≥0∞).toReal)) = 2 ^ (9/4:ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [← he]
  exact coordinate_size hχ hg hc hU hs (by positivity : 0 ≤ (2:ℝ) ^ (3/2:ℝ))
    (fun _ hx => entries_le hχ hg hc F hx) 2

end Curvature.Harmonic.Buffered
