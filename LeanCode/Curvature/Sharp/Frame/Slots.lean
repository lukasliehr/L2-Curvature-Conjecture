import Curvature.Sharp.Frame.Basic

/-!
# A single moving tensor slot

Simultaneously summing over the word and over the replacement
index is invariant under exchanging the selected letter with that
index. This proves skew symmetry and the sharp Hilbert–Schmidt
bound without a factor for the number of words.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

namespace Slot
variable {r : ℕ}

def exchange (k : Fin r) : Word r × Fin 2 ≃ Word r × Fin 2 where
  toFun p := (Function.update p.1 k p.2,p.1 k)
  invFun p := (Function.update p.1 k p.2,p.1 k)
  left_inv p := by simp
  right_inv p := by simp

theorem swap (k : Fin r) (f : Word r → Fin 2 → ℝ) :
    (∑ w, ∑ i, f w i) = ∑ w, ∑ i, f (Function.update w k i) (w k) := by
  simpa only [Fintype.sum_prod_type] using!
    ((exchange k).sum_comp (fun p => f p.1 p.2)).symm

def one (k : Fin r) (B : Fin 2 → Fin 2 → ℝ) (v : ListSpace r) : ListSpace r :=
  WithLp.toLp 2 fun w => ∑ i, B i (w k) * v (Function.update w k i)

theorem one_apply (k : Fin r) (B : Fin 2 → Fin 2 → ℝ) (v : ListSpace r) (w : Word r) :
    one k B v w = ∑ i, B i (w k) * v (Function.update w k i) := rfl

theorem one_sq (k : Fin r) (B : Fin 2 → Fin 2 → ℝ) (v : ListSpace r) :
    ‖one k B v‖ ^ 2 ≤ (∑ i, ∑ j, B i j ^ 2) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => B i (w k))
      (fun i => v (Function.update w k i))) ?_
  simp only [Finset.mul_sum]
  rw [swap k]
  simp only [Function.update_idem,Function.update_eq_self,Function.update_self]
  refine le_of_eq (Finset.sum_congr rfl fun w _ => ?_)
  rw [← Finset.sum_mul,Finset.sum_comm]

theorem one_skew (k : Fin r) (B : Fin 2 → Fin 2 → ℝ) (h : ∀ i j, B i j = -B j i)
    (u v : ListSpace r) : ⟪one k B u,v⟫_ℝ = -⟪u,one k B v⟫_ℝ := by
  simp only [PiLp.inner_apply,Real.inner_apply,one_apply,Finset.mul_sum,Finset.sum_mul]
  rw [swap k]
  simp only [Function.update_self,Function.update_idem,Function.update_eq_self,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by rw [h]; ring

def action (B : Fin 2 → Fin 2 → ℝ) (v : ListSpace r) := ∑ k, one k B v

theorem action_apply (B : Fin 2 → Fin 2 → ℝ) (v : ListSpace r) (w : Word r) :
    action B v w = ∑ k, ∑ i, B i (w k) * v (Function.update w k i) := by
  exact map_sum (EuclideanSpace.proj w : ListSpace r →L[ℝ] ℝ) (fun k => one k B v)
    Finset.univ

theorem action_skew (B : Fin 2 → Fin 2 → ℝ) (h : ∀ i j, B i j = -B j i)
    (u v : ListSpace r) : ⟪action B u,v⟫_ℝ = -⟪u,action B v⟫_ℝ := by
  rw [action,action,sum_inner,inner_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => one_skew k B h u v

theorem action_bound (B : Fin 2 → Fin 2 → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∑ i, ∑ j, B i j ^ 2 ≤ a ^ 2) (v : ListSpace r) :
    ‖action B v‖ ≤ r * a * ‖v‖ := by
  have he (k : Fin r) : ‖one k B v‖ ≤ a * ‖v‖ := by
    refine le_of_sq_le_sq ((one_sq k B v).trans ?_) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => he k).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end Slot
end Curvature.Sharp.Frame
