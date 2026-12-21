import Curvature.Parabolic.Continuation.SlopeProduct.Word

/-!
# Power of the Euclidean Fourier symbol

For `st:strip:slope-product`, summing over ordered strings keeps
all multiplicities. The slope component contributes one further
power, also at derivative order zero.
-/

open Filter MeasureTheory Set
open scoped ContDiff Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Continuation.SlopeProduct
open Graph (Plane)
open Sobolev (axis symbol)
open Ordered (directions Word)

private theorem sym_sq (i : Fin 2) (l : List Plane) (ξ : Plane) :
    ‖symbol (axis i :: l) ξ‖^2 = (2 * π * ξ i)^2 * ‖symbol l ξ‖^2 := by
  simp [symbol,axis,EuclideanSpace.inner_single_right,mul_pow,Real.norm_eq_abs]

private theorem sum_sq (ξ : Plane) :
    ∑ i, (2 * π * ξ i)^2 = 4 * π^2 * ‖ξ‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
  ring

theorem symbol_sum (j : ℕ) (ξ : Plane) :
    (∑ a : Word j, ∑ i : Fin 2, ‖sym a i ξ‖ ^ 2) = (4*π^2*‖ξ‖^2)^(j+1) := by
  induction j with
  | zero =>
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    simp only [sym,directions,List.ofFn_zero,List.map_nil,List.nil_append,sym_sq]
    simpa [symbol] using sum_sq ξ
  | succ j ih =>
    rw [DivCurl.sum_tuples_succ]
    have he (k : Fin 2) (a : Word j) (i : Fin 2) :
        ‖sym (Fin.cons k a) i ξ‖^2 = (2*π*ξ k)^2 * ‖sym a i ξ‖^2 := by
      rw [sym,Ordered.cons,List.cons_append,sym_sq]
      rfl
    simp_rw [he,← Finset.mul_sum]
    rw [← Finset.sum_mul,sum_sq,ih,pow_succ' _ (j+1)]

end Curvature.Parabolic.Continuation.SlopeProduct
