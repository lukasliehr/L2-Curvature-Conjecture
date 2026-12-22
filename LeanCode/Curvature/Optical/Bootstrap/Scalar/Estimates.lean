import Curvature.Optical.Bootstrap.Scalar.Estimates.Base
import Curvature.Optical.Bootstrap.Scalar.Defect

/-!
# Acceleration error and complete ray input bound

Step 3 of `st:fd112-2:scalar`. The two terms involving the second
form and the two terms involving the scalar defect are collected
using the same list as in the primitive. The curvature error uses
only its mixed Fourier sum. Every other contribution is quadratic.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Scalar

open Sharp (X Cutoff)
open Sharp.Euclidean (energy)
open Heat (Profiles)
open Resolvent (mixed mixed_add mixed_sub mixed_product productCost productCost_nonneg
  mixed_lapse_bound lapseCost lapseCost_nonneg mixed_dn dnCost dnCost_nonneg
  mixed_linear kappaBar_energy chi_energy fieldCost_pos)
open WeakRay (tensor)
open Low (flat)
open scoped Classical

variable {C : Cutoff} {p : Profiles} {K₀ h η s B : ℝ} (A : SmallFace C p K₀ h η s)
    {w e : PlaneEvent → X}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

def quadraticCost (K₀ : ℝ) :=
  productCost (tensor 1) (Resolvent.fieldCost K₀) (Resolvent.fieldCost K₀) +
    productCost multiply (Resolvent.fieldCost K₀) (baseCost K₀) +
    productCost dilate (flat K₀ 0) (baseCost K₀)

theorem quadraticCost_nonneg (K₀ : ℝ) : 0 ≤ quadraticCost K₀ :=
  add_nonneg (add_nonneg (productCost_nonneg _ _ _) (productCost_nonneg _ _ _))
    (productCost_nonneg _ _ _)

theorem quadratic_bound :
    mixed C s (quadratic A) ≤ ENNReal.ofReal (quadraticCost K₀ * η ^ 2) := by
  have hf := kappaBar_energy A
  have h₁ := mixed_product A (tensor 1) hf hf
  have h₂ := mixed_product A multiply (chi_energy A) (base_energy A)
  have h₃ := mixed_product A dilate (defect_energy A) (base_energy A)
  have hh := add_bound (productCost_nonneg _ _ _) (productCost_nonneg _ _ _)
    (sq_nonneg _) h₁ h₂
  exact (mixed_sub _ _ _ _).trans (add_bound
    (add_nonneg (productCost_nonneg _ _ _) (productCost_nonneg _ _ _))
    (productCost_nonneg _ _ _) (sq_nonneg _) ((mixed_add _ _ _ _).trans hh) h₃)

def accelerationErrorCost (K₀ B : ℝ) :=
  dnCost K₀ (tensor 1) (Resolvent.fieldCost K₀) + ‖pack.comp halfRotation‖ * |B| +
    lapseCost K₀ * quadraticCost K₀

theorem accelerationErrorCost_nonneg (K₀ B : ℝ) : 0 ≤ accelerationErrorCost K₀ B :=
  add_nonneg (add_nonneg (dnCost_nonneg _ _ _) (by positivity))
    (mul_nonneg (lapseCost_nonneg _) (quadraticCost_nonneg _))

include A in
private theorem reduce_square {x : ℝ≥0∞} {k : ℝ} (hk : 0 ≤ k)
    (hx : x ≤ ENNReal.ofReal (k * η ^ 2)) : x ≤ ENNReal.ofReal (k * η) :=
  hx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by nlinarith only [A.positive,A.input.size.2] : η ^ 2 ≤ η) hk))

theorem error_bound (he : mixed C s e ≤ ENNReal.ofReal (B*η)) :
    mixed C s (error A e) ≤ ENNReal.ofReal (accelerationErrorCost K₀ B * η) := by
  have h₁ := reduce_square A (dnCost_nonneg _ _ _) (mixed_dn A (tensor 1) (kappaBar_energy A))
  have h₂ := mixed_linear C (pack.comp halfRotation)
    (he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self B) A.positive.le)))
  have h₃ := mixed_lapse_bound A (quadratic_bound A)
  rw [← mul_assoc] at h₃
  have h₄ := reduce_square A (mul_nonneg (lapseCost_nonneg _) (quadraticCost_nonneg _)) h₃
  have heq : (1/2:ℝ) • (pack ∘ rotation ∘ e) = (pack.comp halfRotation) ∘ e := by
    funext z
    simp only [Pi.smul_apply,Function.comp_apply,ContinuousLinearMap.comp_apply,halfRotation,
      smul_apply,map_smul]
  rw [error,heq]
  have hb : 0 ≤ ‖pack.comp halfRotation‖ * |B| := by positivity
  exact (mixed_add _ _ _ _).trans (add_bound (add_nonneg (dnCost_nonneg _ _ _) hb)
    (mul_nonneg (lapseCost_nonneg _) (quadraticCost_nonneg _)) A.positive.le
    ((mixed_sub _ _ _ _).trans (add_bound (dnCost_nonneg _ _ _) hb A.positive.le h₁ h₂)) h₄)

def accelerationCost (K₀ B : ℝ) :=
  Resolvent.fieldCost K₀ + primitiveCost K₀ B + accelerationErrorCost K₀ B

theorem accelerationCost_pos (K₀ B : ℝ) : 0 < accelerationCost K₀ B :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (fieldCost_pos _) (primitiveCost_nonneg _ _))
    (accelerationErrorCost_nonneg _ _)

theorem acceleration_bound (hw : energy s w ≤ ENNReal.ofReal (B*η))
    (he : mixed C s e ≤ ENNReal.ofReal (B*η)) :
    energy s (A.setting.list A.setting.kappaBar) + energy s (primitive A w) + mixed C s (error A e)
      ≤ ENNReal.ofReal (accelerationCost K₀ B * η) :=
  add_bound (add_nonneg (fieldCost_pos _).le (primitiveCost_nonneg _ _))
    (accelerationErrorCost_nonneg _ _) A.positive.le
    (add_bound (fieldCost_pos _).le (primitiveCost_nonneg _ _) A.positive.le
      (kappaBar_energy A) (primitive_energy A hw)) (error_bound A he)

end Curvature.Optical.Bootstrap.Scalar
