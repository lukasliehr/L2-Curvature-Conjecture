import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Counting the two orders of an angular pair

Lemma 90.27, `st:ff136-1:orders` (part13.tex, lines 2860–2910).
The index family is a set of subsets. A listing is a right inverse of `forget`,
so a caller can use any choice of orientations.
-/

namespace Curvature

variable {ι : Type*}

/-- The ordered lifts of the pairs belonging to `P`. -/
abbrev OrderedPair (P : Set (Set ι)) :=
  {o : ι × ι // o.1 ≠ o.2 ∧ {o.1, o.2} ∈ P}

namespace OrderedPair

variable {P : Set (Set ι)}

/-- Discard the order of the two indices. -/
def forget (o : OrderedPair P) : P :=
  ⟨{o.val.1, o.val.2}, o.property.2⟩

/-- Reverse the order, keeping the underlying pair. -/
def swap (o : OrderedPair P) : OrderedPair P :=
  ⟨o.val.swap, o.property.1.symm, by
    change {o.val.2, o.val.1} ∈ P
    rw [Set.pair_comm]
    exact o.property.2⟩

@[simp] theorem forget_swap (o : OrderedPair P) : forget (swap o) = forget o :=
  Subtype.ext (Set.pair_comm _ _)

@[simp] theorem swap_swap (o : OrderedPair P) : swap (swap o) = o := rfl

theorem swap_ne (o : OrderedPair P) : swap o ≠ o :=
  fun h => o.property.1.symm (congrArg (fun p : OrderedPair P => p.val.1) h)

theorem eq_or_eq_swap {o o' : OrderedPair P} (h : forget o = forget o') :
    o = o' ∨ o = swap o' := by
  rcases Set.pair_eq_pair_iff.mp (congrArg Subtype.val h) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl (Subtype.ext (Prod.ext ha hb))
  · exact Or.inr (Subtype.ext (Prod.ext ha hb))

/-- A listing exists even when the family or the index type is empty. -/
theorem exists_listing (hP : ∀ p ∈ P, p.ncard = 2) :
    ∃ listing : P → OrderedPair P, Function.RightInverse listing forget := by
  apply Function.Surjective.hasRightInverse
  intro p
  obtain ⟨i, j, hij, heq⟩ := Set.ncard_eq_two.mp (hP p.val p.property)
  exact ⟨⟨(i, j), hij, heq ▸ p.property⟩, Subtype.ext heq.symm⟩

/-- The Boolean records whether we use the given listing or its reverse. -/
noncomputable def listingEquiv (listing : P → OrderedPair P)
    (hl : Function.RightInverse listing forget) : (P × Bool) ≃ OrderedPair P := by
  let order : P × Bool → OrderedPair P := fun t =>
    if t.2 then listing t.1 else swap (listing t.1)
  have underlying (t : P × Bool) : forget (order t) = t.1 := by
    rcases t with ⟨p, b⟩
    cases b <;> simp [order, hl p]
  refine Equiv.ofBijective order ⟨?_, ?_⟩
  · rintro ⟨p, b⟩ ⟨q, c⟩ h
    have hpq : p = q := (underlying (p, b)).symm.trans
      ((congrArg forget h).trans (underlying (q, c)))
    subst q
    cases b <;> cases c
    · rfl
    · exact (swap_ne _ h).elim
    · exact (swap_ne _ h.symm).elim
    · rfl
  · intro o
    rcases eq_or_eq_swap (hl (forget o)).symm with h | h
    · exact ⟨(forget o, true), h.symm⟩
    · exact ⟨(forget o, false), h.symm⟩

open scoped Classical

variable [Fintype ι]

/-- First conclusion of `st:ff136-1:orders`, for any valid listing. -/
theorem sum_orders (listing : P → OrderedPair P) (hl : Function.RightInverse listing forget)
    (z : OrderedPair P → ℝ) :
    ∑ o, z o = ∑ p : P, (z (listing p) + z (swap (listing p))) := by
  rw [← (listingEquiv listing hl).sum_comp z, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

/-- Second conclusion of `st:ff136-1:orders`. The cost charged to each order
is one half of the symmetric cost charged to the unordered pair. -/
theorem sum_comparison (hP : ∀ p ∈ P, p.ncard = 2)
    (Y : P → ℝ) (x W : OrderedPair P → ℝ) (k : ℝ)
    (hW : ∀ o, W (swap o) = W o)
    (hY : ∀ o, Y (forget o) ≤ x o + x (swap o) + k * W o) :
    ∑ p, Y p ≤ ∑ o, x o + k / 2 * ∑ o, W o := by
  obtain ⟨listing, hl⟩ := exists_listing hP
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, sum_orders listing hl]
  refine Finset.sum_le_sum fun p _ => ?_
  have h := hY (listing p)
  rw [hl p] at h
  rw [hW]
  exact h.trans_eq (by ring)

end OrderedPair
end Curvature
