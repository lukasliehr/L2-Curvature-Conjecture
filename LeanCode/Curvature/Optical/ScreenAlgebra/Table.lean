import Curvature.Bel.Null.Table

/-!
# Screen entries of the vacuum array

For `st:mainresultpres:retained-null:algebra` use the observer order
T, e₁, e₂, V of the Bel tensor calculation. Moving V from the last
place to the second makes two transpositions. The oriented area matrix
in this order is therefore still J.
-/

noncomputable section

namespace Curvature.Optical.ScreenAlgebra

open Bel.Null (Index J outgoingVector incomingVector)
open WeylArray (W skewPair trace_entries)

def slot (a : Index) : Slot := a.castSucc.succ

def delta (a i : Index) : ℝ := if a = i then 1 else 0

@[simp] theorem slot_zero : slot 0 = 1 := rfl
@[simp] theorem slot_one : slot 1 = 2 := rfl

theorem area (c a : Index) : WeylArray.epsilon4 0 3 (slot c) (slot a) = J c a := by
  fin_cases c <;> fin_cases a <;> rfl

variable {A D : Block}

theorem first (A D : Block) (c a : Index) :
    W A D (slot c) (slot a) 0 3 = J c a * D 2 2 := by
  fin_cases c <;> fin_cases a
  · exact (zero_mul _).symm
  · exact (one_mul _).symm
  · exact (neg_one_mul _).symm
  · exact (zero_mul _).symm

theorem mixed (ha : A.IsSymm) (hd : D.IsSymm) (hA : A.trace = 0) (hD : D.trace = 0)
    (a i : Index) :
    W A D 0 (slot a) (slot i) 0 + W A D 0 (slot a) (slot i) 3 -
      (W A D 3 (slot a) (slot i) 0 + W A D 3 (slot a) (slot i) 3) =
        A 2 2 * delta a i - D 2 2 * J a i := by
  rw [trace_entries,Fin.sum_univ_three] at hA hD
  fin_cases a <;> fin_cases i
  · change -A 0 0 + -D 0 1 - (-D 1 0 + -(-A 1 1)) =
      A 2 2 * 1 - D 2 2 * 0
    linarith [ha.apply 0 1,hd.apply 0 1]
  · change -A 0 1 + D 0 0 - (-D 1 1 + -A 1 0) =
      A 2 2 * 0 - D 2 2 * 1
    linarith [ha.apply 0 1,hd.apply 0 1]
  · change -A 1 0 + -D 1 1 - (-(-D 0 0) + -(-(-A 0 1))) =
      A 2 2 * 0 - D 2 2 * -1
    linarith [ha.apply 0 1,hd.apply 0 1]
  · change -A 1 1 + D 1 0 - (-(-D 0 1) + -(-A 0 0)) =
      A 2 2 * 1 - D 2 2 * 0
    linarith [ha.apply 0 1,hd.apply 0 1]

theorem outgoing (ha : A.IsSymm) (hd : D.IsSymm) (c a i : Index) :
    W A D (slot c) (slot a) (slot i) 0 + W A D (slot c) (slot a) (slot i) 3 =
      delta a i * outgoingVector A D c - delta c i * outgoingVector A D a := by
  fin_cases c <;> fin_cases a <;> fin_cases i
  all_goals
    first
    | change 0 + 0 =
        1 * outgoingVector A D 0 - 1 * outgoingVector A D 0
    | change 0 + 0 =
        0 * outgoingVector A D 0 - 0 * outgoingVector A D 0
    | change -D 2 0 + -(-A 2 1) =
        0 * outgoingVector A D 0 - 1 * outgoingVector A D 1
    | change -D 2 1 + -A 2 0 =
        1 * outgoingVector A D 0 - 0 * outgoingVector A D 1
    | change -(-D 2 0) + -(-(-A 2 1)) =
        1 * outgoingVector A D 1 - 0 * outgoingVector A D 0
    | change -(-D 2 1) + -(-A 2 0) =
        0 * outgoingVector A D 1 - 1 * outgoingVector A D 0
    | change 0 + 0 =
        0 * outgoingVector A D 1 - 0 * outgoingVector A D 1
    | change 0 + 0 =
        1 * outgoingVector A D 1 - 1 * outgoingVector A D 1
    simp [outgoingVector,ha.apply 0 2,ha.apply 1 2,hd.apply 0 2,hd.apply 1 2] <;> ring

theorem incoming (ha : A.IsSymm) (hd : D.IsSymm) (c a i : Index) :
    W A D (slot c) (slot a) 0 (slot i) - W A D (slot c) (slot a) 3 (slot i) =
      delta a i * incomingVector A D c - delta c i * incomingVector A D a := by
  fin_cases c <;> fin_cases a <;> fin_cases i
  all_goals
    first
    | change 0 - 0 =
        1 * incomingVector A D 0 - 1 * incomingVector A D 0
    | change 0 - 0 =
        0 * incomingVector A D 0 - 0 * incomingVector A D 0
    | change D 2 0 - -A 2 1 =
        0 * incomingVector A D 0 - 1 * incomingVector A D 1
    | change D 2 1 - -(-A 2 0) =
        1 * incomingVector A D 0 - 0 * incomingVector A D 1
    | change -D 2 0 - -(-A 2 1) =
        1 * incomingVector A D 1 - 0 * incomingVector A D 0
    | change -D 2 1 - -(-(-A 2 0)) =
        0 * incomingVector A D 1 - 1 * incomingVector A D 0
    | change 0 - 0 =
        0 * incomingVector A D 1 - 0 * incomingVector A D 1
    | change 0 - 0 =
        1 * incomingVector A D 1 - 1 * incomingVector A D 1
    simp [incomingVector,ha.apply 0 2,ha.apply 1 2,hd.apply 0 2,hd.apply 1 2] <;> ring

end Curvature.Optical.ScreenAlgebra
