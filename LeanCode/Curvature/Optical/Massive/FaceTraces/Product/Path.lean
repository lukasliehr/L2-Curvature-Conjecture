import Curvature.Optical.Massive.FaceTraces.Tensor
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable lifting of a continuous pivot path

For `st:fd110-1:face-traces`, a measurable lift of an L² path
to Fourier order one is unique almost everywhere. The order-one
inclusion is a measurable embedding by the Polish space theorem,
so it suffices to construct the lift separately on almost every slice.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces.Product

open Sharp (X)
open Sobolev (L2Class Hs)
open Heat.Parameter (Time)
open Hodge (intervalMeasure interval_mass)

variable {s : ℝ} {W : Type*} [NormedAddCommGroup W]

theorem measurable_lift [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {u : Time s → H W} (hu : Continuous u) {w : Time s → V W}
    (hw : ∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (w t) = u t) :
    AEStronglyMeasurable w (intervalMeasure s) := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
    (Fourier.separable_euclidean_L2 2 ℝ).1
  letI : ProperSpace W := FiniteDimensional.proper ℂ W
  letI : SeparableSpace (H W) := Fourier.ProductL2.separable volume W
  letI : SecondCountableTopology (V W) :=
    (Hs.store 1 2 W).toHomeomorph.isEmbedding.secondCountableTopology
  letI : MeasurableSpace (H W) := borel _
  letI : BorelSpace (H W) := ⟨rfl⟩
  letI : MeasurableSpace (V W) := borel _
  letI : BorelSpace (V W) := ⟨rfl⟩
  have he : MeasurableEmbedding (Hs.physical (E := W) (d := 2) zero_le_one) :=
    (Hs.physical _).continuous.measurableEmbedding (Hs.physical_injective _)
  exact (he.aemeasurable_comp_iff.mp
    (show AEMeasurable (Hs.physical zero_le_one ∘ w) (intervalMeasure s) from
      hu.aemeasurable.congr (hw.mono fun _ he => he.symm))).aestronglyMeasurable

theorem integrated {U : Type*} [NormedAddCommGroup U]
    (hs : s ∈ Ioc 0 1) {u : Time s → U} {w : Time s → W}
    (hu : MemLp u 2 (intervalMeasure s)) {K B Z₀ : ℝ}
    (hk : 0 ≤ K) (_hb : 0 ≤ B) (hz : 0 ≤ Z₀)
    (hw : ∀ᵐ t ∂intervalMeasure s, ‖w t‖ ≤ K * (‖u t‖ + Z₀) * B) :
    eLpNorm w 2 (intervalMeasure s) ≤ ENNReal.ofReal K *
      (eLpNorm u 2 (intervalMeasure s) + ENNReal.ofReal Z₀) * ENNReal.ofReal B := by
  have hm : intervalMeasure s univ ≤ 1 := by
    rw [interval_mass,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hs.2
  have hc : eLpNorm (fun _ : Time s => Z₀) 2 (intervalMeasure s) ≤ ENNReal.ofReal Z₀ := by
    rw [eLpNorm_const' _ (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num),← ofReal_norm,Real.norm_of_nonneg hz]
    exact mul_le_of_le_one_right' (ENNReal.rpow_le_one hm (by positivity))
  let v : Time s → ℝ := fun t => ‖u t‖ + Z₀
  have hv : eLpNorm v 2 (intervalMeasure s) ≤ eLpNorm u 2 (intervalMeasure s) + ENNReal.ofReal Z₀ :=
    (eLpNorm_add_le hu.1.norm (aestronglyMeasurable_const (b := Z₀)) (by norm_num)).trans
      (add_le_add (eLpNorm_norm u).le hc)
  have he : ∀ᵐ t ∂intervalMeasure s, ‖w t‖ ≤ (K * B) * ‖v t‖ := hw.mono fun t ht => by
    rw [Real.norm_of_nonneg (by dsimp [v]; positivity : 0 ≤ v t),mul_right_comm]
    exact ht
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul he 2).trans ?_
  rw [ENNReal.ofReal_mul hk,mul_right_comm]
  exact mul_le_mul_left (mul_le_mul_right hv _) _

end Curvature.Optical.Massive.FaceTraces.Product
