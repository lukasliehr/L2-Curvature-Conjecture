import Curvature.Tensor.Derivative.Action

/-!
# Changes of tensor components at included endpoints

The transformation formula on tensor powers is an algebraic identity
on the value and first variation. Obtain it for a one-sided derivative
by applying the already proved matrix jet formula to an affine path.
-/

open Filter Set
noncomputable section

namespace Curvature.Optical.Planar

open Tensor

variable {ι κ τ : Type*} {S : Set ℝ} {t : ℝ}

def Variation (S : Set ℝ) (t : ℝ) (P : ℝ → Matrix ι κ ℝ) (D : Matrix ι κ ℝ) : Prop :=
  ∀ i j, HasDerivWithinAt (fun r => P r i j) (D i j) S t

variable {P : ℝ → Matrix ι κ ℝ} {Q : ℝ → Matrix κ τ ℝ}
    {M : Matrix ι κ ℝ} {N : Matrix κ τ ℝ}

theorem Variation.mul [Fintype κ] (h : Variation S t P M) (k : Variation S t Q N) :
    Variation S t (fun r => P r * Q r) (M * Q t + P t * N) := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun a _ => (h i a).mul (k a j)

theorem Variation.power (h : Variation S t P M) (n : ℕ) :
    Variation S t (fun r => powerMatrix n (P r)) (powerDifferential n (P t) M) := by
  intro I J
  simpa only [powerMatrix,powerDifferential,Matrix.of_apply,smul_eq_mul] using
    (HasDerivWithinAt.fun_finsetProd (f := fun i r => P r (I i) (J i))
      (f' := fun i => M (I i) (J i)) (u := Finset.univ) fun i _ => h _ _)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem Variation.connection_power (n : ℕ) {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (h : Variation S t P (P t * B - A * P t)) :
    Variation S t (fun r => powerMatrix n (P r))
      (powerMatrix n (P t) * infinitesimal n B - infinitesimal n A * powerMatrix n (P t)) := by
  have ha := matrixJet_linear (P t) (P t * B - A * P t)
  have he := ((ha.connection_power n).unique (ha.power n) (Eventually.of_forall fun _ => rfl)).2
  rw [he]
  exact h.power n

theorem Variation.parallel {p q : ℕ} {P R : ℝ → Matrix κ κ ℝ}
    {Γ : Matrix κ κ ℝ} {W : ℝ → Entries κ p q} {D : Entries κ p q}
    (hP : Variation S t P (P t * Γ)) (hR : Variation S t R (-(Γ * R t)))
    (hW : Variation S t W D) :
    Variation S t (fun r => Tensor.act (P r) (R r) (W r))
      (Tensor.act (P t) (R t) (Tensor.covar Γ (W t) D)) := by
  have h₁ := Variation.connection_power p (P := P) (t := t) (S := S) (A := 0)
    (B := Γ) (by simpa using hP)
  have h₂ := Variation.connection_power q (P := R) (t := t) (S := S) (A := Γ)
    (B := 0) (by simpa using hR)
  have h := (h₁.mul hW).mul h₂
  simp only [infinitesimal_zero,Matrix.zero_mul,Matrix.mul_zero,sub_zero,zero_sub] at h
  unfold Tensor.act Tensor.covar
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_assoc,sub_eq_add_neg] at h ⊢
  rw [add_comm (_ * (infinitesimal p Γ * _))] at h
  exact h

end Curvature.Optical.Planar
