import Curvature.Hilbert.CovariantProducts.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Sending an ordered list of derivative slots to two factors

The boolean at each slot records the factor receiving that
derivative. At a successor remove the first bit, place the old
slots in order and restore the first slot on the indicated side.
The boolean words are canonically the subsets of the slot set.
-/

open Module
noncomputable section

namespace Curvature.Hilbert.CovariantProducts
open Commuted (Op)

variable {r s t a : ℕ}

structure Distribution (r s t a : ℕ) where
  l : ℕ
  k : ℕ
  op : Op (r+l) (s+k) (t+a)

namespace Distribution
variable (d : Distribution r s t a)

def left : Distribution r s t (a+1) := ⟨d.l+1,d.k,d.op.left⟩
def right : Distribution r s t (a+1) := ⟨d.l,d.k+1,d.op.right⟩

end Distribution

def distribute (A : Op r s t) : (a : ℕ) → (Fin a → Bool) → Distribution r s t a
  | 0, _ => ⟨0,0,A⟩
  | a+1, w =>
    let d := distribute A a (Fin.tail w)
    if w 0 then d.left else d.right

theorem distribute_left (A : Op r s t) (w : Fin a → Bool) :
    distribute A (a+1) (Fin.cons true w) = (distribute A a w).left := by
  rw [distribute,Fin.cons_zero,Fin.tail_cons,if_pos rfl]

theorem distribute_right (A : Op r s t) (w : Fin a → Bool) :
    distribute A (a+1) (Fin.cons false w) = (distribute A a w).right := by
  rw [distribute,Fin.cons_zero,Fin.tail_cons,if_neg (by decide)]

theorem distribute_total (A : Op r s t) (a : ℕ) (w : Fin a → Bool) :
    (distribute A a w).l + (distribute A a w).k = a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    specialize ih (Fin.tail w)
    rw [distribute]
    split <;> simp only [Distribution.left,Distribution.right] <;> omega

theorem distribute_count (A : Op r s t) (a : ℕ) (w : Fin a → Bool) :
    (distribute A a w).l = ∑ i, if w i then 1 else 0 := by
  induction a with
  | zero => simp [distribute]
  | succ a ih =>
    rw [Fin.sum_univ_succ,distribute]
    split
    · change (distribute A a (Fin.tail w)).l + 1 = _
      exact (congrArg (· + 1) (ih (Fin.tail w))).trans (Nat.add_comm _ _)
    · rw [zero_add]
      exact ih (Fin.tail w)

def subsets (a : ℕ) : Finset (Fin a) ≃ (Fin a → Bool) where
  toFun S i := decide (i ∈ S)
  invFun w := Finset.univ.filter fun i => w i
  left_inv S := by ext; simp
  right_inv w := by funext i; simp

def split (A : Op r s t) (J : Finset (Fin a)) := distribute A a (subsets a J)

theorem split_left (A : Op r s t) (J : Finset (Fin a)) : (split A J).l = J.card := by
  rw [split,distribute_count]
  simp [subsets]

theorem split_right (A : Op r s t) (J : Finset (Fin a)) : (split A J).k = a-J.card := by
  have he : (split A J).l + (split A J).k = a := distribute_total A a (subsets a J)
  rw [split_left] at he
  omega

theorem count_subsets (a : ℕ) (f : ℕ → ℝ) :
    (∑ J : Finset (Fin a), f J.card) =
      ∑ b ∈ Finset.range (a+1), (a.choose b : ℝ) * f b := by
  have hu : (Finset.univ : Finset (Fin a)).powerset = Finset.univ := by ext; simp
  rw [← hu,Finset.sum_powerset,Finset.card_univ,Fintype.card_fin]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Curvature.Hilbert.CovariantProducts
