import Curvature.Weighted.TensorChange.Ellipticity
import Curvature.Einstein.Basic
import Curvature.Angular.Sphere

/-!
# Pointwise comparison for the inverse metric

The algebraic conclusions of Lemma 70.25 (`st:fd094-2:phase-inverse`)
hold without a derivative or defect bound. This is useful for the
speed estimate at arbitrary nonzero momenta.
-/

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.PhaseInverse

open Angular (Space)
open Einstein (Mat)
open Weighted.TensorChange (Comparable)

variable {A : Mat 3} {Λ : ℝ}

theorem inner_bounds {a b : ℝ} (hc : Comparable A a b) (P : Space) :
    a * ‖P‖^2 ≤ ⟪P, euclideanOperator A P⟫ ∧
    ⟪P, euclideanOperator A P⟫ ≤ b * ‖P‖^2 := by
  change _ ≤ ⟪P, A.toEuclideanLin P⟫ ∧ ⟪P, A.toEuclideanLin P⟫ ≤ _
  rw [← matrix_form_inner]
  exact hc P

theorem positive (hs : A.IsSymm) (hc : Comparable A Λ⁻¹ Λ) (hΛ : 1 ≤ Λ) : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs)
  intro v hv
  rw [star_trivial]
  let P : Space := WithLp.toLp 2 v
  have hp : P ≠ 0 := fun he => hv (congrArg WithLp.ofLp he)
  exact (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hΛ))
    (sq_pos_of_pos (norm_pos_iff.mpr hp))).trans_le (hc P).1

theorem comparable (hs : A.IsSymm) (hc : Comparable A Λ⁻¹ Λ) (hΛ : 1 ≤ Λ) :
    Comparable A⁻¹ Λ⁻¹ Λ := by
  have hi := inv_pos.mpr (zero_lt_one.trans_le hΛ)
  simpa only [Comparable, inv_inv] using
    (positive_matrix_bounds hs hi ((inv_le_one_of_one_le₀ hΛ).trans hΛ) hc).2.2

theorem vector (hs : A.IsSymm) (hc : Comparable A Λ⁻¹ Λ) (hΛ : 1 ≤ Λ) (P : Space) :
    ‖euclideanOperator A⁻¹ P‖^2 ≤ Λ * ⟪P, euclideanOperator A⁻¹ P⟫ := by
  have h := (inner_bounds hc (euclideanOperator A⁻¹ P)).1
  rw [← euclideanOperator_mul, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (positive hs hc hΛ).det_pos.ne'), euclideanOperator_one,
    real_inner_comm] at h
  exact (inv_mul_le_iff₀ (zero_lt_one.trans_le hΛ)).mp h

theorem operator_le (hs : A.IsSymm) (hc : Comparable A Λ⁻¹ Λ) (hΛ : 1 ≤ Λ) :
    ‖euclideanOperator A⁻¹‖ ≤ Λ := by
  have hp := zero_le_one.trans hΛ
  refine ContinuousLinearMap.opNorm_le_bound _ hp fun P => le_of_sq_le_sq ?_ (by positivity)
  refine (vector hs hc hΛ P).trans ((mul_le_mul_of_nonneg_left
    (inner_bounds (comparable hs hc hΛ) P).2 hp).trans_eq ?_)
  rw [mul_pow, sq Λ, mul_assoc]

end Curvature.Exterior.PhaseInverse
