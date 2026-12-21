import Curvature.Initial.FirstOrder.Tensor.Pair

/-!
# Differentiating the mixed tensor pairing

The metric and inverse metric satisfy opposite connection identities.
Applying the tensor power rule to each group of slots and cycling
the last matrix around the trace gives the two covariant derivatives.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.FirstOrder.Tensor
open RicciCoordinates (Mat)
open Curvature.Tensor (Entries MatrixJet powerMatrix infinitesimal infinitesimal_neg
  infinitesimal_transpose covar)

variable {m r s : ℕ}

private theorem transpose_jet {ι κ : Type*}
    {X : ℝ → Matrix ι κ ℝ} {M D : Matrix ι κ ℝ} (h : MatrixJet X M D) :
    MatrixJet (fun t => (X t)ᵀ) Mᵀ Dᵀ :=
  ⟨by rw [h.value],fun i j => h.deriv j i⟩

private theorem trace_jet {ι : Type*} [Fintype ι]
    {X : ℝ → Matrix ι ι ℝ} {M D : Matrix ι ι ℝ} (h : MatrixJet X M D) :
    HasDerivAt (fun t => Matrix.trace (X t)) (Matrix.trace D) 0 :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h.deriv i i

private theorem cyclic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W D : Matrix ι κ ℝ) (P A : Matrix ι ι ℝ) (Q B : Matrix κ κ ℝ) :
    Matrix.trace (Dᵀ * (P * W * Q) +
      Wᵀ * (((P*A - -Aᵀ*P)*W + P*D)*Q + (P*W)*(Q*(-Bᵀ) - B*Q))) =
    Matrix.trace ((D + A*W - W*B)ᵀ * (P*W*Q)) +
      Matrix.trace (Wᵀ * (P*(D + A*W - W*B)*Q)) := by
  have he : Matrix.trace (Bᵀ * (Wᵀ * (P * (W * Q)))) =
      Matrix.trace (Wᵀ * (P * (W * (Q * Bᵀ)))) := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_mul,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_neg,Matrix.mul_assoc,he]
  ring

theorem pair_deriv {X : ℝ → Entries (Fin 3) r s} {M D : Entries (Fin 3) r s}
    {Y : ℝ → Mat 3} {G A : Mat 3} (hX : MatrixJet X M D)
    (hG : MatrixJet Y G (G * A - (-Aᵀ) * G))
    (hI : MatrixJet (fun t => (Y t)⁻¹) G⁻¹ (G⁻¹ * (-Aᵀ) - A * G⁻¹)) :
    HasDerivAt (fun t => pair (Y t) (X t) (X t))
      (pair G (covar A M D) M + pair G M (covar A M D)) 0 := by
  have hd := trace_jet ((transpose_jet hX).mul
    (((hG.connection_power r).mul hX).mul (hI.connection_power s)))
  rw [infinitesimal_neg,infinitesimal_neg,← infinitesimal_transpose,
    ← infinitesimal_transpose,cyclic] at hd
  exact hd

end Curvature.Initial.FirstOrder.Tensor
