import Curvature.Calculus.MetricMatrix
import Curvature.Elliptic.Background.Algebra
import Curvature.Tensor.Derivative.Matrix

/-!
# Covariant array lengths in an orthogonal eigenbasis

Part 19, `st:fm190-1:matrix-norm`. Columns of the orthogonal matrix
give the new basis vectors in the old frame. A covariant array acts
on these columns, one in each slot. We use the same contraction
`MetricMatrix.squared` as for the intrinsic tensor norm.
-/

open Matrix Module
open scoped Matrix

noncomputable section

namespace Curvature.MatrixNorm
open Tensor (powerMatrix powerMatrix_mul powerMatrix_one)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {G Q : Matrix ι ι ℝ}

/-- Simultaneous change of all covariant indices. -/
def rotate (Q : Matrix ι ι ℝ) (A : (Fin p → ι) → ℝ) : (Fin p → ι) → ℝ :=
  A ᵥ* powerMatrix p Q

/-- Compatibility with the project's lower-slot transition convention. -/
theorem rotate_components {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b c : Basis ι ℝ V) (A : Tensor V 0 p) (J : Fin p → ι) :
    rotate (Tensor.transition c b) (fun I => Tensor.components b 0 p A (Fin.elim0, I)) J =
      Tensor.components c 0 p A (Fin.elim0, J) := by
  rw [Tensor.components_transition b c, Fintype.sum_subsingleton _ Fin.elim0]
  simp only [rotate, vecMul, dotProduct, powerMatrix, Matrix.of_apply,
    Finset.univ_eq_empty, Finset.prod_empty, one_mul, mul_comm]

omit [DecidableEq ι] in
theorem rotate_zero (Q : Matrix ι ι ℝ) (A : (Fin 0 → ι) → ℝ) : rotate Q A = A := by
  funext i
  simp only [rotate, vecMul, dotProduct, powerMatrix, Matrix.of_apply,
    Fintype.sum_subsingleton _ i, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

omit [Fintype ι] in
private theorem power_diagonal (p : ℕ) (l : ι → ℝ) :
    powerMatrix p (diagonal l) = diagonal (fun I => ∏ k, l (I k)) := by
  ext I J
  simp [powerMatrix, Matrix.diagonal_apply, Fintype.prod_ite_zero, ← funext_iff]

private theorem dot_diagonal (l : ι → ℝ) (A : ι → ℝ) :
    A ⬝ᵥ diagonal l *ᵥ A = ∑ i, l i * A i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dot_rotate (Q : Matrix ι ι ℝ) (l : ι → ℝ) (A : (Fin p → ι) → ℝ) :
    A ⬝ᵥ powerMatrix p (Q * diagonal l * Qᵀ) *ᵥ A =
      ∑ I : Fin p → ι, (∏ k, l (I k)) * rotate Q A I ^ 2 := by
  have ht : powerMatrix p Qᵀ = (powerMatrix p Q)ᵀ := rfl
  rw [powerMatrix_mul, powerMatrix_mul, power_diagonal, ht, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose, dot_diagonal]
  rfl

private theorem squared_dot (G : Matrix ι ι ℝ) (A : (Fin p → ι) → ℝ) :
    MetricMatrix.squared G A = A ⬝ᵥ powerMatrix p G⁻¹ *ᵥ A := by
  simp only [MetricMatrix.squared, mulVec, dotProduct, powerMatrix, Matrix.of_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The Euclidean square sum is unchanged in the new frame. -/
theorem sum_sq (hQ : Q * Qᵀ = 1) (A : (Fin p → ι) → ℝ) :
    (∑ I, A I ^ 2) = ∑ I, rotate Q A I ^ 2 := by
  simpa [hQ, dotProduct, sq] using dot_rotate Q (fun _ => 1) A

/-- One inverse eigenvalue occurs in each covariant slot. -/
theorem squared {l : ι → ℝ} (hi : G⁻¹ = Q * diagonal (fun i => (l i)⁻¹) * Qᵀ)
    (A : (Fin p → ι) → ℝ) :
    MetricMatrix.squared G A =
      ∑ I : Fin p → ι, (∏ k, l (I k))⁻¹ * |rotate Q A I| ^ 2 := by
  rw [squared_dot, hi, dot_rotate]
  simp only [sq_abs, Finset.prod_inv_distrib]

/-- The orthogonal diagonalization, determinant and inverse use the same
eigenvectors. The formula is simultaneous for every rank including zero. -/
theorem matrix_norm (hG : G.PosDef) :
    let Q : Matrix ι ι ℝ := hG.isHermitian.eigenvectorUnitary
    let l := hG.isHermitian.eigenvalues
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ (∀ i, 0 < l i) ∧ G = Q * diagonal l * Qᵀ ∧
    G.det = ∏ i, l i ∧ (diagonal l)⁻¹ = diagonal (fun i => (l i)⁻¹) ∧
    G⁻¹ = Q * (diagonal l)⁻¹ * Qᵀ ∧
    ∀ (p : ℕ) (A : (Fin p → ι) → ℝ),
      MetricMatrix.squared G A = (∑ I : Fin p → ι, (∏ k, l (I k))⁻¹ * |rotate Q A I| ^ 2) ∧
      (∑ I, A I ^ 2) = ∑ I, rotate Q A I ^ 2 := by
  intro Q l
  obtain ⟨_, he, hleft, hdet⟩ :=
    Elliptic.real_spectral_decomposition (isHermitian_iff_isSymm.mp hG.isHermitian)
  have hright : Q * Qᵀ = 1 := mul_eq_one_comm.mp hleft
  have hl : ∀ i, 0 < l i := hG.eigenvalues_pos
  have hd : diagonal l * diagonal (fun i => (l i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (hl _).ne']
  have hinv := Matrix.inv_eq_right_inv hd
  have hi : G⁻¹ = Q * (diagonal l)⁻¹ * Qᵀ := by
    apply Matrix.inv_eq_right_inv
    calc
      _ = Q * (diagonal l * (Qᵀ * Q) * (diagonal l)⁻¹) * Qᵀ := by
        conv_lhs => lhs; rw [he]
        simp only [Matrix.mul_assoc]
        rfl
      _ = 1 := by rw [hleft, Matrix.mul_one, hinv, hd, Matrix.mul_one, hright]
  refine ⟨hleft, hright, hl, he, hdet, hinv, hi, fun p A => ⟨?_, sum_sq hright A⟩⟩
  rw [hinv] at hi
  exact squared hi A

/-- The slot comparison used on spatial and observer arrays. The lower
and upper quadratic bounds need not be reciprocals. -/
theorem squared_bounds (hG : G.PosDef) {a b : ℝ} (ha : 0 < a)
    (hv : ∀ v : EuclideanSpace ℝ ι, a * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ b * ‖v‖ ^ 2) (A : (Fin p → ι) → ℝ) :
    (b ^ p)⁻¹ * (∑ I, A I ^ 2) ≤ MetricMatrix.squared G A ∧
    MetricMatrix.squared G A ≤ (a ^ p)⁻¹ * ∑ I, A I ^ 2 := by
  obtain ⟨_, _, hl, _, _, _, _, h⟩ := matrix_norm hG
  have he := (spectral_bounds hG.isHermitian a b).mp hv
  have h₁ (I : Fin p → ι) : a ^ p ≤ ∏ k, hG.isHermitian.eigenvalues (I k) := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => ha.le)
      (fun k _ => (he (I k)).1)
  have h₂ (I : Fin p → ι) : (∏ k, hG.isHermitian.eigenvalues (I k)) ≤ b ^ p := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun k _ => (hl (I k)).le)
      (fun k _ => (he (I k)).2)
  rw [(h p A).1, (h p A).2, Finset.mul_sum, Finset.mul_sum]
  simp only [sq_abs]
  exact ⟨Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right
    (inv_anti₀ ((pow_pos ha p).trans_le (h₁ I)) (h₂ I)) (sq_nonneg _),
    Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right
      (inv_anti₀ (pow_pos ha p) (h₁ I)) (sq_nonneg _)⟩

end Curvature.MatrixNorm
