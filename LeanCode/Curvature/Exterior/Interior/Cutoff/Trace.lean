import Curvature.Exterior.Interior.Cutoff.Product

/-!
# Trace of the localized Hessian

For `st:fd094-1:schauder-step` use the coefficient defect on the
principal term alone. The remainder is traced with the identity
matrix, of Frobenius norm √3.
-/

open Set
open scoped Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Interior.Cutoff

open Einstein (Mat)
open Extension.Ball.Density (D₁ D₂)

variable {r s ε H : ℝ} {u : Space → ℝ} {A : Space → Mat 3} {B : Space → Space} {x : Space}

private theorem split_trace (r s : ℝ) (A : Space → Mat 3) (B : Space → Space)
    (u : Space → ℝ) (x : Space) :
    tr (principal r s u x) = χ r s x ^ 2 * J A B u x +
      (∑ i, ∑ j, (1 - A x) i j * principal r s u x i j) - χ r s x ^ 2 * ⟪B x,D₁ u x⟫ := by
  have he (T : Array₂) : (∑ i, ∑ j, (1 - A x) i j * T i j) =
      tr T - ∑ i, ∑ j, A x i j * T i j := by
    simp only [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,Matrix.one_apply,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rfl
  have hf : (∑ i, ∑ j, A x i j * principal r s u x i j) =
      χ r s x ^ 2 * ∑ i, ∑ j, A x i j * D₂ u x i j := by
    simp only [principal,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]
  rw [he,hf,J]
  ring

theorem trace_point (hχ : χ r s x ∈ Icc (0:ℝ) 1) (ha : ‖A x - 1‖ ≤ ε) (hb : ‖B x‖ ≤ H)
    (u : Space → ℝ) :
    ‖tr (D₂ (test r s u) x)‖ ≤ ‖J A B u x‖ + ε * ‖principal r s u x‖ +
      H * ‖χ r s x • D₁ u x‖ + √3 * ‖remainder r s u x‖ := by
  have hs : χ r s x ^ 2 ≤ χ r s x := by
    rw [sq]
    exact mul_le_of_le_one_left hχ.1 hχ.2
  have hJ : ‖χ r s x ^ 2 * J A B u x‖ ≤ ‖J A B u x‖ := by
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hs.trans hχ.2)
  have hB : ‖χ r s x ^ 2 * ⟪B x,D₁ u x⟫‖ ≤ H * ‖χ r s x • D₁ u x‖ := by
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,norm_smul,
      Real.norm_of_nonneg hχ.1,mul_left_comm H]
    exact mul_le_mul hs ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (abs_nonneg _) hχ.1
  have hA := (contract_le (1-A x) (principal r s u x)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_rev _ _).trans_le ha) (norm_nonneg _))
  have he : D₂ (test r s u) x = principal r s u x + remainder r s u x := by
    rw [remainder,Pi.sub_apply,add_comm,sub_add_cancel]
  rw [he,map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (trace_bound _))
  rw [split_trace r s A B]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hJ hA)) hB)

end Curvature.Exterior.Interior.Cutoff
