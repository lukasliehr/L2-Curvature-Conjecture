import Curvature.Bel.Null.Expand

/-!
# Null components from the six-pair table

The last spatial axis in the observer frame has spatial index 2.
In the following identities the energy uses the complete ordered sum,
including both copies of each off-diagonal entry.
-/

open Module
noncomputable section

namespace Curvature.Bel.Null

open WeylArray

def outgoingBlock (A D : Block) : Square :=
  let v := A 0 0 - A 1 1 + 2 * D 0 1
  let w := 2 * A 0 1 - D 0 0 + D 1 1
  !![v,w;w,-v]

def outgoingVector (A D : Block) : Vector :=
  ![-A 0 2 - D 1 2, -A 1 2 + D 0 2]

def incomingVector (A D : Block) : Vector :=
  ![-A 0 2 + D 1 2, -A 1 2 - D 0 2]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {b : Basis Slot ℝ V} {F : Tensor V 0 4} {A D : Block}

theorem alpha_table (he : entries b F = W A D) (ha : A.IsSymm) (hd : D.IsSymm) :
    alpha b F = outgoingBlock A D := by
  ext i j
  rw [alpha_eq,he]
  fin_cases i <;> fin_cases j
  · change A 0 0 + D 0 1 + (D 1 0 + -A 1 1) = A 0 0 - A 1 1 + 2 * D 0 1
    rw [hd.apply 0 1]
    ring
  · change A 0 1 + -D 0 0 + (D 1 1 + -(-A 1 0)) = 2 * A 0 1 - D 0 0 + D 1 1
    rw [ha.apply 0 1]
    ring
  · change A 1 0 + D 1 1 + (-D 0 0 + -(-A 0 1)) = 2 * A 0 1 - D 0 0 + D 1 1
    rw [ha.apply 0 1]
    ring
  · change A 1 1 + -D 1 0 + (-D 0 1 + -(-(-A 0 0))) = -(A 0 0 - A 1 1 + 2 * D 0 1)
    rw [hd.apply 0 1]
    ring

theorem beta_table (he : entries b F = W A D) (h : PairSkew (value F)) :
    beta b F = outgoingVector A D ∧ betaBar b F = incomingVector A D := by
  constructor
  · funext i
    rw [(beta_eq b h i).1,he]
    fin_cases i <;> rfl
  · funext i
    rw [(beta_eq b h i).2,he]
    fin_cases i
    · change -A 0 2 - -D 1 2 = -A 0 2 + D 1 2
      rw [sub_neg_eq_add]
    · rfl

theorem flux_three (A D : Block) :
    flux A D 2 = 2 * ∑ r, (A 0 r * D 1 r - A 1 r * D 0 r) := by
  rw [flux_cyclic]
  rfl

/-- Eliminate just the two final diagonal entries using the trace conditions. -/
theorem flux_table (ha : A.IsSymm) (hd : D.IsSymm) (hA : A.trace = 0) (hD : D.trace = 0) :
    energy A D + flux A D 2 = 1/4 * squareSq (outgoingBlock A D) +
      3/2 * vectorSq (outgoingVector A D) + 1/2 * vectorSq (incomingVector A D) +
      3/2 * (A 2 2 ^ 2 + D 2 2 ^ 2) := by
  rw [trace_entries,Fin.sum_univ_three] at hA hD
  have ea : A 2 2 = -(A 0 0 + A 1 1) := by linarith
  have ed : D 2 2 = -(D 0 0 + D 1 1) := by linarith
  rw [flux_three]
  simp [energy,blockLengthSq,squareSq,vectorSq,outgoingBlock,outgoingVector,incomingVector,
    Fin.sum_univ_three,Fin.sum_univ_two,ha.apply 0 1,ha.apply 0 2,ha.apply 1 2,
    hd.apply 0 1,hd.apply 0 2,hd.apply 1 2,ea,ed]
  ring

end Curvature.Bel.Null
