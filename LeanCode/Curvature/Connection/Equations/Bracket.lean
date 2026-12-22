import Curvature.Connection.Equations.Frame

/-!
# Linearity of the matrix commutator

Rules for the commutator of square matrices over a commutative real algebra,
stated for the bracket used in the frame algebra. They support Lemmas
`st:connection:J-lemma`, `st:connection:A0` and the later source formulas.
-/

noncomputable section

namespace Curvature.Connection.Bracket

variable {n ι B : Type*} [Fintype n] [CommRing B] (U V W : Matrix n n B)

theorem add_right : ⁅U, V + W⁆ = ⁅U, V⁆ + ⁅U, W⁆ := by
  simp only [Ring.lie_def, mul_add, add_mul]; abel
theorem add_left : ⁅U + V, W⁆ = ⁅U, W⁆ + ⁅V, W⁆ := by
  simp only [Ring.lie_def, mul_add, add_mul]; abel
theorem sub_right : ⁅U, V - W⁆ = ⁅U, V⁆ - ⁅U, W⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul]; abel
theorem sub_left : ⁅U - V, W⁆ = ⁅U, W⁆ - ⁅V, W⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul]; abel
theorem neg_right : ⁅U, -V⁆ = -⁅U, V⁆ := by
  simp only [Ring.lie_def, mul_neg, neg_mul]; abel
theorem neg_left : ⁅-U, V⁆ = -⁅U, V⁆ := by
  simp only [Ring.lie_def, mul_neg, neg_mul]; abel
theorem self : ⁅U, U⁆ = 0 := by rw [Ring.lie_def, sub_self]
theorem zero_right : ⁅U, (0 : Matrix n n B)⁆ = 0 := by
  rw [Ring.lie_def, mul_zero, zero_mul, sub_self]

theorem sum_right (s : Finset ι) (f : ι → Matrix n n B) :
    ⁅U, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅U, f i⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
theorem sum_left (s : Finset ι) (f : ι → Matrix n n B) :
    ⁅∑ i ∈ s, f i, U⁆ = ∑ i ∈ s, ⁅f i, U⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

theorem smul_right (b : B) : ⁅U, b • V⁆ = b • ⁅U, V⁆ := by
  simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
theorem smul_left (b : B) : ⁅b • U, V⁆ = b • ⁅U, V⁆ := by
  simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

variable [Algebra ℝ B]

theorem real_right (c : ℝ) : ⁅U, c • V⁆ = c • ⁅U, V⁆ := by
  simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
theorem real_left (c : ℝ) : ⁅c • U, V⁆ = c • ⁅U, V⁆ := by
  simp only [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

end Curvature.Connection.Bracket
