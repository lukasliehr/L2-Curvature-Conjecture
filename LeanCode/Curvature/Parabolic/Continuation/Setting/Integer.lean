import Curvature.Parabolic.GraphSetting
import Curvature.Sobolev.ThreeSmooth
import Curvature.Sobolev.SmoothWeak

/-!
# Integer spatial sizes of the continuation problem

The sum over multi-indices uses every index once. Derivative
slots outside that sum remain ordered, in particular both mixed
Hessian entries occur in the pointwise Hessian norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane Ambient Field Label strip slope)
open Sobolev (L2Class Hs MultiIndex axis)

open Sobolev (indices directional coordinateDirections Gradient classicalGradient)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def spatialPartial (α : MultiIndex 2) (f : Plane → E) :=
  directional (coordinateDirections α) f

def integerSq (m : ℕ) (f : Plane → E) : ℝ≥0∞ :=
  ∑ α ∈ indices 2 m, eLpNorm (spatialPartial α f) 2 volume ^ 2

def integerNorm (m : ℕ) (f : Plane → E) : ℝ≥0∞ := integerSq m f ^ (1/2:ℝ)

def gradientNorm (m : ℕ) (f : Plane → E) : ℝ≥0∞ :=
  (∑ i : Fin 2, integerNorm m (fun y => classicalGradient f y i) ^ 2) ^ (1/2:ℝ)

def secondArray (f : Plane → E) (x : Plane) : Gradient 2 (Gradient 2 E) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
    fderiv ℝ (fun y => classicalGradient f y j) x (axis i)

theorem secondArray_sq (f : Plane → E) (x : Plane) :
    ‖secondArray f x‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2,
      ‖fderiv ℝ (fun y => classicalGradient f y j) x (axis i)‖ ^ 2 := by
  rw [Sobolev.gradient_norm_sq]
  exact Finset.sum_congr rfl fun _ _ => Sobolev.gradient_norm_sq _

theorem spatialPartial_eq (α : MultiIndex 2) (f : Plane → E) :
    spatialPartial α f = Mixed.derivs axis α f := (Mixed.derivs_axis _ _).symm

@[simp] theorem spatialPartial_zero (f : Plane → E) : spatialPartial 0 f = f := by
  rw [spatialPartial_eq,Mixed.derivs_zero]

theorem integerNorm_sq (m : ℕ) (f : Plane → E) : integerNorm m f ^ 2 = integerSq m f := by
  rw [integerNorm,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

theorem gradientNorm_sq (m : ℕ) (f : Plane → E) :
    gradientNorm m f ^ 2 = ∑ i : Fin 2, integerNorm m (fun y => classicalGradient f y i) ^ 2 := by
  rw [gradientNorm,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

theorem integerNorm_integral (m : ℕ) (f : Plane → E) :
    integerNorm m f ^ 2 = ∑ α ∈ indices 2 m, ∫⁻ y, ‖spatialPartial α f y‖ₑ ^ 2 := by
  rw [integerNorm_sq,integerSq]
  refine Finset.sum_congr rfl fun α _ => ?_
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := spatialPartial α f)
    (μ := volume) (p := 2) two_ne_zero

theorem integerNorm_finite_iff (m : ℕ) (f : Plane → E) :
    integerNorm m f < ⊤ ↔ ∀ α ∈ indices 2 m, eLpNorm (spatialPartial α f) 2 volume < ⊤ := by
  rw [integerNorm,ENNReal.rpow_lt_top_iff_of_pos (by positivity),integerSq,ENNReal.sum_lt_top]
  simp [ENNReal.pow_lt_top_iff]

end Curvature.Parabolic.Continuation
