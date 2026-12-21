import Curvature.Registration.Family.Caps
import Curvature.Registration.Family.Physical

/-!
# Physical curvature integrals through a change of scale

Lemma 125.16 (`st:fd188-2:member`). Both integrals are on the
original physical fibre. The power of r is one after squaring the
zero-order ambient norm. The identity allows infinite values.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Harmonic (X volumeMeasure)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace FamilyConstants
variable (F : FamilyConstants)

def CE := 24 * F.Λ * (1 + 4*F.Λ^2)^4 / 4

theorem CE_pos : 0 < F.CE := by
  have hh := F.Λ_pos
  unfold CE
  positivity

end FamilyConstants

namespace Family
theorem integral_sq {Y : Type*} [MeasurableSpace Y] (f : Y → ℝ) (μ : Measure Y) :
    (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero).symm
end Family

namespace StripWindow
variable {K v₀ : ℝ} (W : StripWindow K v₀) (s : W.J)
attribute [local instance] Temporal.Space.leaf_countable

def ambientSq (x : W.Original s) := ‖W.dev.curvatureLength s x‖ₑ ^ 2

theorem ambientSq_measurable : Measurable (W.ambientSq s) :=
  ((W.dev.maximal_vacuum s).continuous_WLength 0).measurable.enorm.pow_const _

theorem ambientSq_integral :
    (∫⁻ p, W.ambientSq s p ∂W.dev.volume s) = W.dev.curvatureSize s ^ 2 :=
  Family.integral_sq _ _

theorem ambientSq_bound (hs : s ∈ W.U) (E : Set (W.Original s)) :
    (∫⁻ p in E, W.ambientSq s p ∂W.dev.volume s) ≤ ENNReal.ofReal (K^2) := by
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
  rw [W.ambientSq_integral,ENNReal.ofReal_pow W.window.curvature.nonnegative]
  exact pow_le_pow_left₀ zero_le (W.window.curvature.bound s hs).1 _

theorem scaled_integral (E : Set (W.Original s)) :
    (∫⁻ p in E, W.leafSq s 0 p ∂W.leafVolume s) =
      ENNReal.ofReal W.r * ∫⁻ p in E, W.ambientSq s p ∂W.dev.volume s := by
  have H := (Scaling.curvature_norms (W.dev.space.spacelike s) b₀ W.scale 0 E).1
  rw [IsLorentzian.observerL2_eq_eLpNorm,IsLorentzian.observerL2_eq_eLpNorm,
    Nat.cast_zero,zero_add,← Real.sqrt_eq_rpow] at H
  have hh := congrArg (fun z : ℝ≥0∞ => z^2) H
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt W.scale.le] at hh
  unfold leafSq ambientSq
  rw [Family.integral_sq,Family.integral_sq]
  exact hh

end StripWindow
end Curvature.Registration
