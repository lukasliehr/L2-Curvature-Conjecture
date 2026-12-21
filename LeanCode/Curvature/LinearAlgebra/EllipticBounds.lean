import Curvature.Analysis.MatrixEstimates

/-!
# Elliptic matrices acting on Euclidean arrays

Lemma `st:fm005-1:matrix-bounds`. Expand the right factor in an
orthonormal eigenbasis and transpose to obtain the left product.
The norm of a matrix throughout this file is the Frobenius norm.
-/

open Matrix Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature

private theorem elliptic_product {n : ℕ} {Λ : ℝ} (hΛ : 0 < Λ)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (l : Fin n → ℝ)
    (he : ∀ i, A *ᵥ (e i).ofLp = l i • (e i).ofLp)
    (hl : ∀ i, l i ∈ Icc Λ⁻¹ Λ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖B * A‖ ≤ Λ * ‖B‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [matrix_basis_sum _ e,mul_pow,matrix_basis_sum _ e,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have ha : euclideanOperator A (e i) = l i • e i := by
    rw [euclideanOperator_apply,he]
    rfl
  have hp := (inv_pos.mpr hΛ).le.trans (hl i).1
  rw [euclideanOperator_mul,ha,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hl i).2 (norm_nonneg _)) _

theorem elliptic_matrix_bounds {Λ : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hΛ : 1 ≤ Λ)
    (hb : ∀ x : EuclideanSpace ℝ (Fin 3), Λ⁻¹ * ‖x‖^2 ≤ x.ofLp ⬝ᵥ A *ᵥ x.ofLp ∧
      x.ofLp ⬝ᵥ A *ᵥ x.ofLp ≤ Λ * ‖x‖^2) :
    (∃ (e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (l : Fin 3 → ℝ),
      ∀ i, l i ∈ Icc Λ⁻¹ Λ ∧ (l i)⁻¹ ∈ Icc Λ⁻¹ Λ ∧
        A *ᵥ (e i).ofLp = l i • (e i).ofLp ∧ A⁻¹ *ᵥ (e i).ofLp = (l i)⁻¹ • (e i).ofLp) ∧
    A.det ∈ Icc (Λ⁻¹ ^ 3) (Λ ^ 3) ∧
    ∀ B : Matrix (Fin 3) (Fin 3) ℝ, ‖A * B‖ ≤ Λ * ‖B‖ ∧
      ‖A⁻¹ * B‖ ≤ Λ * ‖B‖ ∧ ‖B * A⁻¹‖ ≤ Λ * ‖B‖ := by
  have hpos := zero_lt_one.trans_le hΛ
  have hi := inv_pos.mpr hpos
  obtain ⟨⟨e,l,hl,he,_,hei⟩,hd,_⟩ :=
    positive_matrix_bounds hA hi ((inv_le_one_of_one_le₀ hΛ).trans hΛ) hb
  have hinv (i) : (l i)⁻¹ ∈ Icc Λ⁻¹ Λ := by
    have hlp := hi.trans_le (hl i).1
    exact ⟨(inv_le_inv₀ hpos hlp).mpr (hl i).2,
      ((inv_le_inv₀ hlp hi).mpr (hl i).1).trans_eq (inv_inv Λ)⟩
  refine ⟨⟨e,l,fun i => ⟨hl i,hinv i,he i,hei i⟩⟩,hd,fun B => ⟨?_,?_,
    elliptic_product hpos e _ hei hinv B⟩⟩
  · rw [← frobenius_transpose (A * B),transpose_mul,hA.eq,← frobenius_transpose B]
    exact elliptic_product hpos e l he hl Bᵀ
  · rw [← frobenius_transpose (A⁻¹ * B),transpose_mul,hA.inv.eq,← frobenius_transpose B]
    exact elliptic_product hpos e _ hei hinv Bᵀ

end Curvature
