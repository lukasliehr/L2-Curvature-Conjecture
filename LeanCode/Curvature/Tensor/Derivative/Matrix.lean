import Curvature.Tensor.ChangeBasis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-!
# Differentiating a change of tensor frame

For each group of slots we use the matrix indexed by words in the original
basis. A curve of matrices is differentiated entrywise. This keeps the
argument independent of the choice of a matrix norm.
-/

open Filter Finset Topology

noncomputable section

namespace Curvature.Tensor

/-- All entries have the indicated value and first derivative at zero. -/
structure MatrixJet {ι κ : Type*} (P : ℝ → Matrix ι κ ℝ) (M dM : Matrix ι κ ℝ) : Prop where
  value : P 0 = M
  deriv : ∀ i j, HasDerivAt (fun t => P t i j) (dM i j) 0

variable {ι κ τ : Type*}

theorem MatrixJet.unique {P Q : ℝ → Matrix ι κ ℝ} {M M' N N' : Matrix ι κ ℝ}
    (h : MatrixJet P M M') (k : MatrixJet Q N N') (e : P =ᶠ[𝓝 0] Q) : M = N ∧ M' = N' := by
  refine ⟨h.value.symm.trans (e.eq_of_nhds.trans k.value), ?_⟩
  ext i j
  exact ((h.deriv i j).congr_of_eventuallyEq
    (e.symm.mono fun t ht => congrArg (fun A => A i j) ht)).unique (k.deriv i j)

theorem MatrixJet.mul [Fintype κ] {P : ℝ → Matrix ι κ ℝ} {Q : ℝ → Matrix κ τ ℝ}
    {M M' : Matrix ι κ ℝ} {N N' : Matrix κ τ ℝ}
    (h : MatrixJet P M M') (k : MatrixJet Q N N') :
    MatrixJet (fun t => P t * Q t) (M * N) (M' * N + M * N') := by
  refine ⟨by rw [h.value, k.value], ?_⟩
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro a _
  simpa only [h.value, k.value] using! (h.deriv i a).mul (k.deriv a j)

theorem matrixJet_const (M : Matrix ι κ ℝ) : MatrixJet (fun _ => M) M 0 :=
  ⟨rfl, fun _ _ => hasDerivAt_const _ _⟩

theorem matrixJet_linear (M D : Matrix ι κ ℝ) :
    MatrixJet (fun t : ℝ => M + t • D) M D := by
  refine ⟨by simp, fun i j => ?_⟩
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (D i j)).const_add (M i j)

/-- Simultaneous action on all slots of one variance. -/
def powerMatrix (r : ℕ) (M : Matrix ι κ ℝ) : Matrix (Fin r → ι) (Fin r → κ) ℝ :=
  Matrix.of fun I J => ∏ i, M (I i) (J i)

theorem powerMatrix_mul [Fintype κ] (r : ℕ) (M : Matrix ι κ ℝ) (N : Matrix κ τ ℝ) :
    powerMatrix r (M * N) = powerMatrix r M * powerMatrix r N := by
  ext I J
  simp only [powerMatrix, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum, prod_mul_distrib]

@[simp] theorem powerMatrix_one [DecidableEq ι] (r : ℕ) :
    powerMatrix r (1 : Matrix ι ι ℝ) = 1 := by
  ext I J
  simp [powerMatrix, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff]

/-- First variation of all slots at once. -/
def powerDifferential (r : ℕ) (M D : Matrix ι κ ℝ) : Matrix (Fin r → ι) (Fin r → κ) ℝ :=
  Matrix.of fun I J =>
    ∑ i, (∏ j ∈ univ.erase i, M (I j) (J j)) * D (I i) (J i)

theorem MatrixJet.power (r : ℕ) {P : ℝ → Matrix ι κ ℝ} {M D : Matrix ι κ ℝ}
    (h : MatrixJet P M D) :
    MatrixJet (fun t => powerMatrix r (P t)) (powerMatrix r M) (powerDifferential r M D) := by
  refine ⟨by rw [h.value], fun I J => ?_⟩
  simpa only [powerMatrix, powerDifferential, Matrix.of_apply, h.value, smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (f := fun i t => P t (I i) (J i)) (f' := fun i => D (I i) (J i))
      (u := univ) fun i _ => h.deriv _ _)

/-- Infinitesimal action of the connection matrix on all indices. -/
def infinitesimal [DecidableEq ι] (r : ℕ) (A : Matrix ι ι ℝ) := powerDifferential r 1 A

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The transformation law for a change of frame automatically passes to
every tensor power. This proof includes the case of no slots. -/
theorem MatrixJet.connection_power (r : ℕ) {P : ℝ → Matrix ι κ ℝ} {M : Matrix ι κ ℝ}
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (h : MatrixJet P M (M * B - A * M)) :
    MatrixJet (fun t => powerMatrix r (P t)) (powerMatrix r M)
      (powerMatrix r M * infinitesimal r B - infinitesimal r A * powerMatrix r M) := by
  have ha := matrixJet_linear 1 (-A)
  have hb := matrixJet_linear 1 B
  have hm := matrixJet_const M
  have h₁ := (ha.mul hm).mul hb
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero,
    Matrix.neg_mul] at h₁
  rw [neg_add_eq_sub] at h₁
  have h₂ := ((ha.power r).mul (hm.power r)).mul (hb.power r)
  have hzero : powerDifferential r M 0 = 0 := by
    ext
    simp [powerDifferential]
  have hneg : powerDifferential r 1 (-A) = -infinitesimal r A := by
    ext
    simp [powerDifferential, infinitesimal, Finset.sum_neg_distrib]
  simp only [powerMatrix_one, hzero, hneg, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_zero, add_zero, Matrix.neg_mul] at h₂
  rw [neg_add_eq_sub] at h₂
  have he := ((h₁.power r).unique h₂ (Eventually.of_forall fun t => by
    simp only [powerMatrix_mul])).2
  unfold infinitesimal at *
  rw [← he]
  exact h.power r

end Curvature.Tensor
