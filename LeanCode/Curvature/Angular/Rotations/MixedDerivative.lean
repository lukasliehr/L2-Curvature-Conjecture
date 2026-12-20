import Curvature.Angular.Rotations.Moments
import Curvature.Angular.Comparison.Polynomial

/-!
# The two derivatives of the angular polynomial

Pointwise calculation for Lemma 80.64 (`st:p1-sphere:positive`). The
calculation on ambient polynomials holds before imposing either tangency
or unit length. The two sums also include the case of the empty polynomial.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

variable {p : Space → ℝ}

theorem IsPoly.P_comp (hp : IsPoly p) (N : ℕ) : IsPoly (fun z => P N (p z)) :=
  IsPoly.sum (Finset.range N) (f := fun j z => p z ^ j) fun _ _ => hp.pow _

theorem R_F (hp : IsPoly p) (N : ℕ) (i : Fin 3) (z : Space) :
    R i (fun v => F N (p v)) z = P N (p z) * R i p z := by
  unfold F P
  rw [R_sum (Finset.range N) (f := fun j v => p v ^ (j + 1) / ((j : ℝ) + 1))
    (fun _ _ => (hp.pow _).div_const _), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => R_powerTerm hp j i z

theorem R_P (hp : IsPoly p) (N : ℕ) (i : Fin 3) (z : Space) :
    R i (fun v => P N (p v)) z = T N (p z) * R i p z := by
  cases N with
  | zero => simp [P, T]
  | succ N =>
    unfold P T
    rw [R_sum _ (f := fun j v => p v ^ j) (fun _ _ => hp.pow _), Finset.sum_range_succ']
    simp only [R_pow hp, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
      zero_mul, add_zero, Finset.sum_mul]

theorem mixedDerivative_eq (N : ℕ) (i j : Fin 3) (z w : Space) :
    mixedDerivative N i j z w =
      T N (xSpace z w) / 4 * (⟪w, V i z⟫ * ⟪z, V j w⟫) +
      P N (xSpace z w) / 2 * ⟪V i z, V j w⟫ := by
  have hw (v : Space) :
      R j (fun u => F N (xSpace v u)) w = P N (xSpace v w) * (⟪v, V j w⟫ / 2) := by
    rw [R_F (isPoly_xSpace_right v), R_xSpace_right]
  unfold mixedDerivative
  rw [funext hw, R_mul ((isPoly_xSpace w).P_comp N) ((isPoly_inner (V j w)).div_const _),
    R_P (isPoly_xSpace w), R_xSpace, R_div_const (isPoly_inner (V j w)), R_inner,
    real_inner_comm w (V i z)]
  ring

end Curvature.Angular
