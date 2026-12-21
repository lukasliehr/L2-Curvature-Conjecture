import Curvature.Weighted.Elliptic.Critical.Outer.Product
import Curvature.Weighted.Elliptic.Critical.Outer.Derivatives

/-!
# Pointwise errors from a single outer cutoff

For `sc:weighted-elliptic:scalar-critical`, separate the bounded
first derivative, the second derivative in L³ and the drift in L³.
This keeps the undifferentiated solution paired with its L⁶ norm.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.Outer

open RicciCoordinates (Mat)
open Extension.Ball.Density (D₁ D₂)

def firstCost : ℝ := 3 * unitCost
def ellipticity (Λ : ℝ) : ℝ := √3 * Λ
def derivativeCost (Λ : ℝ) : ℝ := 2 * ellipticity Λ * firstCost
def secondWeight (L : ℝ) (x : X) := weight x * ‖D₂ (outerCut L) x‖

def expansion (G : X → Mat 3) (L : ℝ) (x : X) (f : ℝ) (d : X) (u : ℝ) :=
  outerCut L x * f - 2 * cross (G x)⁻¹ (D₁ (outerCut L) x) d -
    (contract (G x)⁻¹ (D₂ (outerCut L) x) - driftTerm G x (D₁ (outerCut L) x)) * u

theorem pointwise (G : X → Mat 3) {L Λ : ℝ} (hL : 1 ≤ L) (x : X) (f : ℝ) (d : X) (u : ℝ)
    (hi : ‖(G x)⁻¹‖ ≤ ellipticity Λ) :
    ‖weight x * expansion G L x f d u‖ ≤
      ‖weight x * f‖ + derivativeCost Λ * ‖d‖ +
      (ellipticity Λ * (secondWeight L x * ‖u‖) + firstCost * (‖drift G x‖ * ‖u‖)) := by
  let a := D₁ (outerCut L) x
  let B := D₂ (outerCut L) x
  let M := (G x)⁻¹
  have hw := (weight_pos x).le
  have h₀ : 0 ≤ ellipticity Λ := (norm_nonneg _).trans hi
  have h₁ : weight x * ‖a‖ ≤ firstCost := (weighted hL x).1
  have h₂ : weight x * ‖2 * cross M a d‖ ≤ derivativeCost Λ * ‖d‖ := by
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_eq_abs]
    calc
      _ ≤ weight x * (2 * (ellipticity Λ * (‖a‖ * ‖d‖))) := by
        gcongr; exact (cross_bound M a d).trans (mul_le_mul_of_nonneg_right hi (by positivity))
      _ = 2 * ellipticity Λ * (weight x * ‖a‖) * ‖d‖ := by ring
      _ ≤ _ := by unfold derivativeCost; gcongr
  have h₃ : weight x * ‖contract M B‖ ≤ ellipticity Λ * secondWeight L x := by
    rw [Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((scalar_contraction M B).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) hw).trans_eq (mul_left_comm ..)
  have h₄ : weight x * ‖driftTerm G x a‖ ≤ firstCost * ‖drift G x‖ := by
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (drift_gradient G x a) hw).trans ?_
    rw [mul_comm ‖drift G x‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  rw [expansion,norm_mul,Real.norm_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans ?_
    rw [mul_add,norm_mul (outerCut L x),norm_mul (weight x),Real.norm_of_nonneg hw]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (outerCut_bound ..)) hw) h₂
  · rw [norm_mul,← mul_assoc,← mul_assoc,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (norm_sub_le _ _) hw).trans (by rw [mul_add]; exact add_le_add h₃ h₄)) (norm_nonneg _)

end Curvature.Weighted.Elliptic.Outer
