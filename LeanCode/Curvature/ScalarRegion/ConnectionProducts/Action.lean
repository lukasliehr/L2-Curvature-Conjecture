import Curvature.Cartan.Slab
import Curvature.Analysis.MatrixEstimates

/-!
# Norm of the infinitesimal action in mixed tensor slots

Lemma 124.8 (`st:fm187-1:connection-products`). For one slot the
summation over the input and output indices is a permutation of
the product of the full component index with one free index.
This gives the exact factor p+q, including zero.
-/

open Filter Module Set Function
open scoped ENNReal Real Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Tensor
open Connection (Mat squares)

variable {r s : ℕ}

private def exchange (i : Fin r) :
    ((Fin r → Slot) × Slot) ≃ ((Fin r → Slot) × Slot) where
  toFun p := (update p.1 i p.2,p.1 i)
  invFun p := (update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp

private theorem slot_sum (i : Fin r) (c : Slot → ℝ) (f : (Fin r → Slot) → ℝ) :
    ∑ I, c (I i) * (∑ k, f (update I i k)) = (∑ k, c k) * ∑ I, f I := by
  have he := Fintype.sum_equiv (exchange i)
    (fun p => c (p.1 i) * f (update p.1 i p.2)) (fun p => c p.2 * f p.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  rw [Finset.mul_sum]
  simpa only [Finset.mul_sum,Finset.sum_mul] using he

def single (U : Mat) (W : Entries Slot r s) (i : Fin r) : Entries Slot r s :=
  Matrix.of fun I J => ∑ k, U (I i) k * W (update I i k) J

theorem norm_sq (W : Entries Slot r s) : ‖W‖^2 = ∑ I, ∑ J, W I J ^2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]

theorem single_bound (U : Mat) (W : Entries Slot r s) (i : Fin r) :
    ‖single U W i‖ ≤ ‖U‖ * ‖W‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_sq,norm_sq,frobenius_norm_sq]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [← slot_sum i (fun k => ∑ l, U k l ^ 2) (fun I => W I J ^ 2)]
  exact Finset.sum_le_sum fun I _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => U (I i) k) (fun k => W (update I i k) J)

theorem upper_bound (U : Mat) (W : Entries Slot r s) :
    ‖infinitesimal r U * W‖ ≤ r * (‖U‖ * ‖W‖) := by
  have he : infinitesimal r U * W = ∑ i, single U W i := by
    ext I J
    simp only [upper_action,Matrix.sum_apply,single,Matrix.of_apply]
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => single_bound U W i)).trans_eq ?_)
  simp

theorem action_norm (U : Mat) (W : Entries Slot r s) :
    ‖curvatureAction U W‖ ≤ ((r+s : ℕ) : ℝ) * ‖U‖ * ‖W‖ := by
  have h : ‖W * infinitesimal s U‖ ≤ s * (‖U‖ * ‖W‖) := by
    rw [← Matrix.frobenius_norm_transpose,Matrix.transpose_mul,infinitesimal_transpose]
    simpa only [Matrix.frobenius_norm_transpose] using upper_bound Uᵀ Wᵀ
  refine (norm_sub_le _ _).trans ((add_le_add (upper_bound U W) h).trans_eq ?_)
  push_cast
  ring

theorem action_bound (U : Mat) (W : Entries Slot r s) :
    √(∑ I, ∑ J, curvatureAction U W I J ^ 2) ≤
      ((r+s : ℕ) : ℝ) * √(squares U) * √(∑ I, ∑ J, W I J ^ 2) := by
  rw [← norm_sq,← norm_sq,squares,← frobenius_norm_sq,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact action_norm U W

end Curvature.ScalarRegion.ConnectionProducts
