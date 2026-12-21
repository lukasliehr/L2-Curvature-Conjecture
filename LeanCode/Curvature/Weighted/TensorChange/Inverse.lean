import Curvature.Harmonic.MetricChange.Chain
import Curvature.Weighted.Basic

/-!
# Small coordinate perturbations

Lemma 133.2. The Frobenius smallness of the perturbation implies
invertibility and a uniform bound for the actual inverse differential.

See `st:fm204-1:tensor-change`.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.TensorChange

open Harmonic.MetricChange
open Extension.Ball.Density (D₁ D₂)
open RicciCoordinates (Mat)

variable {U V : Set X} {v : X → X} {x : X} {h F : X → Mat 3}

theorem jac_id_add (hv : DifferentiableAt ℝ v x) :
    jac (id + v) x = 1 + jac v x := by
  rw [jac,fderiv_add (differentiableAt_id) hv,map_add,jac]
  have hi : fderiv ℝ (id : X → X) x = euclideanOperator (1 : Mat 3) := by
    ext1 u
    rw [fderiv_id,euclideanOperator_one]
    rfl
  rw [hi,matrixOf_operator]

theorem invert (hv : DifferentiableAt ℝ v x) (hb : ‖jac v x‖ ≤ 1/4) :
    (jac (id+v) x).det ≠ 0 ∧ (fderiv ℝ (id+v) x).IsInvertible ∧
    ‖(fderiv ℝ (id+v) x).inverse‖ ≤ 2 ∧ ‖(jac (id+v) x)⁻¹‖ ≤ 6 := by
  let J := jac (id+v) x
  let P := euclideanOperator J⁻¹
  have he := (opNorm_le_frobenius _).trans hb
  obtain ⟨hu,hn⟩ := matrix_small_inverse (he.trans_lt (by norm_num : (1:ℝ)/4 < 1))
  rw [← jac_id_add hv] at hu hn
  have hd : IsUnit J.det := J.isUnit_iff_isUnit_det.mp hu
  have hP : ‖P‖ ≤ 2 := hn.trans ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith))
  have hl : Function.LeftInverse P (fderiv ℝ (id+v) x) := by
    intro w
    change euclideanOperator J⁻¹ (fderiv ℝ (id+v) x w) = w
    rw [← operator_jac,← euclideanOperator_mul,Matrix.nonsing_inv_mul _ hd,euclideanOperator_one]
  have hr : Function.RightInverse P (fderiv ℝ (id+v) x) := by
    intro w
    unfold P
    rw [← operator_jac,← euclideanOperator_mul,Matrix.mul_nonsing_inv _ hd,euclideanOperator_one]
  let e := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (id+v) x) P hl hr
  refine ⟨hd.ne_zero,⟨e,rfl⟩,?_,?_⟩
  · rw [show fderiv ℝ (id+v) x = e.toContinuousLinearMap from rfl,ContinuousLinearMap.inverse_equiv]
    exact hP
  · simpa only [P,J,matrixOf_operator,show (3:ℝ)*2 = 6 by norm_num] using matrixOf_bound hP

theorem perturbation (hv : DifferentiableAt ℝ v x) (hb : ‖jac v x‖ ≤ 1/4) (B : Mat 3) :
    let P := (jac (id+v) x)⁻¹
    ‖Pᵀ * B * P - 1‖ ≤ 200000 * (‖B-1‖ + ‖jac v x‖) := by
  intro P
  obtain ⟨hd,_,_,hp⟩ := invert hv hb
  have he : P-1 = -(P * jac v x) := by
    have hh : P * (1 + jac v x) = 1 := by
      rw [← jac_id_add hv]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
    rw [mul_add,mul_one] at hh
    calc
      P-1 = P - (P + P * jac v x) := congrArg (P - ·) hh.symm
      _ = _ := by abel
  have h₀ : ‖P-1‖ ≤ 6 * ‖jac v x‖ := by
    rw [he,norm_neg]
    exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have h₁ : ‖Pᵀ * (B-1) * P‖ ≤ 6 * ‖B-1‖ * 6 := by
    exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul
      ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
        ((frobenius_transpose P).le.trans hp) (norm_nonneg _))) hp (norm_nonneg _) (by positivity))
  have h₂ : ‖(P-1)ᵀ * P‖ ≤ 6 * ‖jac v x‖ * 6 := (Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul ((frobenius_transpose _).le.trans h₀) hp (norm_nonneg _) (by positivity))
  rw [show Pᵀ * B * P - 1 = Pᵀ * (B-1) * P + (P-1)ᵀ * P + (P-1) by
    rw [mul_sub,mul_one,sub_mul,transpose_sub,transpose_one,sub_mul,one_mul]; abel]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [h₁,h₂,h₀,norm_nonneg (B-1),norm_nonneg (jac v x)]

end Curvature.Weighted.TensorChange
