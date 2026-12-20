import Curvature.Tensor.Derivative.Matrix

/-!
# Infinitesimal action in mixed tensor coordinates

The derivative is the ordinary derivative of components, plus the action
on output indices, minus the action on input indices. A simultaneous
change of frame cancels both derivatives of the transition matrices.
-/

open Filter Topology

noncomputable section

namespace Curvature.Tensor

/-- Curried component arrays, viewed as matrices with multi-index rows and columns. -/
abbrev Entries (ι : Type*) (r s : ℕ) := Matrix (Fin r → ι) (Fin s → ι) ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ℕ}

/-- Transform an array from one frame to another. The first matrix acts on the
upper slots. The second matrix acts on the lower slots. -/
def act (B A : Matrix ι ι ℝ) (W : Entries ι r s) : Entries ι r s :=
  powerMatrix r B * W * powerMatrix s A

/-- The derivative of the components in a frame parallel to first order. -/
def covar (Γ : Matrix ι ι ℝ) (W D : Entries ι r s) : Entries ι r s :=
  D + infinitesimal r Γ * W - W * infinitesimal s Γ

omit [DecidableEq ι] in
theorem act_apply (B A : Matrix ι ι ℝ) (W : Entries ι r s) (I : Fin r → ι) (J : Fin s → ι) :
    act B A W I J = ∑ K : Fin r → ι, ∑ L : Fin s → ι,
      (∏ i, B (I i) (K i)) * (∏ j, A (L j) (J j)) * W K L := by
  simp only [act, Matrix.mul_apply, Finset.sum_mul, powerMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

@[simp] theorem act_one (W : Entries ι r s) : act 1 1 W = W := by simp [act]

omit [DecidableEq ι] in
theorem act_comp (B A C D : Matrix ι ι ℝ) (W : Entries ι r s) :
    act C D (act B A W) = act (C * B) (A * D) W := by
  simp only [act, powerMatrix_mul, Matrix.mul_assoc]

/-- Comparison of the two first derivatives in a moving basis. The reverse
transition is differentiated with the roles of the two connections reversed. -/
theorem covar_transition {B A : ℝ → Matrix ι ι ℝ} {M N Γ Δ : Matrix ι ι ℝ}
    {X Y : ℝ → Entries ι r s} {W W' V V' : Entries ι r s}
    (hB : MatrixJet B M (M * Γ - Δ * M)) (hA : MatrixJet A N (N * Δ - Γ * N))
    (hX : MatrixJet X W W') (hY : MatrixJet Y V V')
    (he : Y =ᶠ[𝓝 0] fun t => act (B t) (A t) (X t)) :
    covar Δ V V' = act M N (covar Γ W W') := by
  have ht := ((hB.connection_power r).mul hX).mul (hA.connection_power s)
  obtain ⟨rfl, rfl⟩ := hY.unique ht he
  simp only [covar, act, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]
  abel

omit [Fintype ι] in
/-- The constant frame is a special case. -/
@[simp] theorem infinitesimal_zero (r : ℕ) : infinitesimal r (0 : Matrix ι ι ℝ) = 0 := by
  ext
  simp [infinitesimal, powerDifferential]

omit [Fintype ι] in
theorem infinitesimal_neg (r : ℕ) (Γ : Matrix ι ι ℝ) :
    infinitesimal r (-Γ) = -infinitesimal r Γ := by
  ext
  simp [infinitesimal, powerDifferential, Finset.sum_neg_distrib]

/-- No invertibility away from zero is needed for this first-order formula. -/
theorem MatrixJet.covar {X : ℝ → Entries ι r s} {W D : Entries ι r s}
    (hX : MatrixJet X W D) (Γ : Matrix ι ι ℝ) :
    MatrixJet (fun t : ℝ => act (1 + t • Γ) (1 + t • -Γ) (X t)) W
      (Tensor.covar Γ W D) := by
  have ht := (((matrixJet_linear 1 Γ).power r).mul hX).mul ((matrixJet_linear 1 (-Γ)).power s)
  simpa only [powerMatrix_one, Matrix.one_mul, Matrix.mul_one,
    ← show ∀ (n : ℕ) (A : Matrix ι ι ℝ), infinitesimal n A = powerDifferential n 1 A from
      fun _ _ => rfl, infinitesimal_neg, Matrix.mul_neg, ← sub_eq_add_neg, add_comm D,
      act, Tensor.covar] using ht

end Curvature.Tensor
