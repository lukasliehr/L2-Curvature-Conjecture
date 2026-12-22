import Curvature.Initial.PhysicalTransfer.Gradient
import Curvature.Parabolic.GraphCoefficients.Inverse

/-!
# Inverse metric and its individual Cartesian entries

For `st:physical-metric:word-transfer:normalized`, each inverse
factor acts with Euclidean operator norm at most two. The right
factor is estimated by transposition in Frobenius norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.PhysicalTransfer
open Extension.Classical (X Sym eSym Matrix3 matrixField Choices Setup)
open Parabolic.Graph (Field)
open Sobolev (classicalGradient Gradient gradient_norm_sq axis S₃)
open Inversion (G defect n₀ n₁ N δ)
open Annulus (CutoffInput Parameters)
open Weighted (unweightedNorm weightedNorm)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Matrix
open Annulus.Preparation (sup entry)
open MatrixBounds (frobenius_mul)
open Annulus.Defects (comparison)

variable {g : Field} (hg : Inversion.Metric g) (hc : comparison g)

include hg hc

theorem op (x : X) : ‖euclideanOperator (G g x)‖ ≤ 2 :=
  (Parabolic.Graph.op_inverse (hg.positive x) (by norm_num : (0:ℝ) < 1/2)
    (fun v => (hc x v).1)).trans_eq (by norm_num)

theorem inverse_deviation (x : X) : ‖G g x - 1‖ ≤ 2 * ‖g x - 1‖ := by
  have he : G g x * (g x - 1) = -(G g x - 1) := by
    rw [G,mul_sub,mul_one,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (hg.positive x).det_pos.ne'),neg_sub]
  rw [← norm_neg,← he]
  exact (frobenius_mul ..).trans (mul_le_mul_of_nonneg_right (op hg hc x) (norm_nonneg _))

theorem inverse_deriv (x v : X) :
    ‖fderiv ℝ (G g) x v‖ ≤ 4 * ‖fderiv ℝ g x v‖ := by
  let A := fderiv ℝ g x v
  let B := G g x
  have hB := op hg hc x
  have hs : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp (hg.inverse.positive x).isHermitian
  have h₁ : ‖A * B‖ ≤ 2 * ‖A‖ := by
    rw [← frobenius_transpose (A*B),transpose_mul,hs.eq,← frobenius_transpose A]
    exact (frobenius_mul ..).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  unfold G
  rw [MatrixBounds.inverse_derivative (hg.smooth.differentiable (by simp) x)
    (hg.positive x).det_pos.ne',neg_mul,neg_mul,norm_neg,Matrix.mul_assoc]
  exact (frobenius_mul B (A*B)).trans
    ((mul_le_mul hB h₁ (norm_nonneg _) (by norm_num)).trans_eq (by unfold A; ring))

theorem inverse_gradient (x : X) :
    ‖classicalGradient (G g) x‖ ≤ 4 * ‖classicalGradient g x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [gradient_norm_sq,mul_pow,gradient_norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (inverse_deriv hg hc x (axis i)) 2

omit hg hc in
theorem entry_gradient (h : ContDiff ℝ ∞ g) (x : X) (i j : Fin 3) :
    ‖classicalGradient (fun z => g z i j) x‖ ≤ ‖classicalGradient g x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [gradient_norm_sq,gradient_norm_sq]
  refine Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖classicalGradient (RicciCoordinates.coord i j ∘ g) x l‖ ≤ _
  rw [gradient_map h,Real.norm_eq_abs]
  exact entry _ _ _

omit hg hc in
theorem nine {u : Fin 3 → Fin 3 → ℝ≥0∞} {A : ℝ≥0∞} (hu : ∀ i j, u i j ≤ A) :
    ∑ i, ∑ j, u i j ≤ 9 * A := by
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hu i j).trans_eq ?_
  simp
  ring

omit hg hc in
theorem n₀_le (g : Field) : n₀ (defect g) ≤ 9 * sup g := by
  apply nine
  intro i j
  exact eLpNorm_mono fun x => entry (g x - 1) i j

omit hg hc in
theorem n₁_le (h : ContDiff ℝ ∞ g) :
    n₁ (defect g) ≤ 9 * eLpNorm (classicalGradient g) 3 volume := by
  rw [Inversion.n₁_defect]
  exact nine fun i j => eLpNorm_mono fun x => entry_gradient h x i j

theorem inverse_zero :
    n₀ (defect (G g)) ≤ 9 * (2 * sup g) := by
  refine (n₀_le _).trans (mul_le_mul_right ?_ _)
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (inverse_deviation hg hc)) _

theorem inverse_one :
    n₁ (defect (G g)) ≤ 9 * (4 * eLpNorm (classicalGradient g) 3 volume) := by
  refine (n₁_le hg.inverse.smooth).trans (mul_le_mul_right ?_ _)
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (inverse_gradient hg hc)) _

end Curvature.Initial.PhysicalTransfer
