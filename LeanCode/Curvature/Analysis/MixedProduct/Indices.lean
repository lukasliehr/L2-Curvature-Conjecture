import Curvature.Sobolev.SchwartzCoordinates

/-!
# Multi-index binomial coefficients

Combinatorial part of Lemma 18.3 (`st:fm020-1:mixed-product`).
Adding one coordinate derivative splits the product rule into two
sums. We reindex one by adding a coordinate vector and prove directly
that Pascal's rule gives the product of the coordinate binomials.
-/

open Curvature.Sobolev

namespace Curvature.Mixed

variable {d : ℕ}

/-- An ordered list in which coordinate `i` occurs `α i` times. -/
def word (α : MultiIndex d) : List (Fin d) :=
  (List.finRange d).flatMap fun i => List.replicate (α i) i

/-- The multi-index of one derivative in a coordinate. -/
def unitIndex (i : Fin d) : MultiIndex d := Pi.single i 1

@[simp] theorem multiplicity_word (α : MultiIndex d) : multiplicity (word α) = α := by
  funext i
  rw [Sobolev.multiplicity, word, List.count_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange d), List.toFinset_finRange]
  simp [List.count_replicate]

theorem multiplicity_cons (i : Fin d) (l : List (Fin d)) :
    multiplicity (i :: l) = multiplicity l + unitIndex i := by
  funext j
  simp [Sobolev.multiplicity, List.count_cons, unitIndex, Pi.single_apply, eq_comm (a := j) (b := i)]

theorem index_induction {motive : MultiIndex d → Prop} (α : MultiIndex d)
    (base : motive 0) (step : ∀ β i, motive β → motive (β + unitIndex i)) : motive α := by
  rw [← multiplicity_word α]
  induction word α with
  | nil => exact base
  | cons i l ih => rw [multiplicity_cons]; exact step _ _ ih

theorem word_add_perm (α : MultiIndex d) (i : Fin d) :
    (word (α + unitIndex i)).Perm (i :: word α) := by
  apply List.perm_iff_count.mpr
  intro j
  change multiplicity _ j = multiplicity _ j
  rw [multiplicity_cons, multiplicity_word, multiplicity_word]

/-- Exactly the finite lower interval in the coordinatewise partial order. -/
def subindices (α : MultiIndex d) : Finset (MultiIndex d) :=
  Fintype.piFinset fun i => Finset.range (α i + 1)

@[simp] theorem mem_subindices {α β : MultiIndex d} : β ∈ subindices α ↔ β ≤ α := by
  simp [subindices, Pi.le_def]

@[simp] theorem subindices_zero : subindices (0 : MultiIndex d) = {0} := by
  ext β
  simp [mem_subindices]

/-- Multi-index coefficient `∏ i, (α i).choose (β i)`. -/
def binomial (α β : MultiIndex d) : ℕ := ∏ i, (α i).choose (β i)

@[simp] theorem binomial_zero (α : MultiIndex d) : binomial α 0 = 1 := by
  simp [binomial]

theorem binomial_of_not_le {α β : MultiIndex d} (h : ¬ β ≤ α) : binomial α β = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, β i ≤ α i from h)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt (not_le.mp hi))

private theorem unitIndex_le (β : MultiIndex d) (i : Fin d) : unitIndex i ≤ β ↔ 0 < β i := by
  constructor
  · intro h
    simpa [unitIndex] using! h i
  · intro h j
    by_cases hj : j = i
    · simpa [unitIndex, hj] using! h
    · simp [unitIndex, Pi.single_eq_of_ne hj]

theorem binomial_step (α β : MultiIndex d) (i : Fin d) :
    binomial (α + unitIndex i) β =
      binomial α β + if 0 < β i then binomial α (β - unitIndex i) else 0 := by
  let T := ∏ j ∈ Finset.univ.erase i, (α j).choose (β j)
  have split (a b : MultiIndex d) (he : ∀ j, j ≠ i → a j = α j ∧ b j = β j) :
      binomial a b = (a i).choose (b i) * T := by
    unfold binomial
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    obtain ⟨ha, hb⟩ := he j (Finset.mem_erase.mp hj).1
    rw [ha, hb]
  rw [split _ _ (by intro j hj; simp [unitIndex, Pi.single_eq_of_ne hj]),
    split α β (by intros; exact ⟨rfl, rfl⟩),
    split α (β - unitIndex i) (by intro j hj; simp [unitIndex, Pi.single_eq_of_ne hj])]
  simp only [Pi.add_apply, Pi.sub_apply, unitIndex, Pi.single_eq_same]
  cases β i with
  | zero => simp
  | succ k => simp [Nat.choose_succ_succ, add_mul, add_comm]

private theorem sub_ordered : OrderedSub (MultiIndex d) where
  tsub_le_iff_right _ _ _ := forall_congr' fun _ => tsub_le_iff_right

attribute [local instance] sub_ordered

/-- Reindex the two ways of assigning one additional derivative.
The zero and upper boundary terms are included without extending
either input field beyond the multi-indices being differentiated. -/
theorem sum_binomial_step {G : Type*} [AddCommMonoid G] (α : MultiIndex d) (i : Fin d)
    (H : MultiIndex d → MultiIndex d → G) :
    ∑ β ∈ subindices (α + unitIndex i), binomial (α + unitIndex i) β •
      H β (α + unitIndex i - β) =
    ∑ β ∈ subindices α, binomial α β •
      (H β (α - β + unitIndex i) + H (β + unitIndex i) (α - β)) := by
  simp only [binomial_step, add_smul, ite_smul, zero_smul, smul_add, Finset.sum_add_distrib]
  congr 1
  · have hs : subindices α ⊆ subindices (α + unitIndex i) :=
      fun _ h => mem_subindices.mpr ((mem_subindices.mp h).trans le_self_add)
    rw [← Finset.sum_subset hs (by
      intro β _ hβ
      rw [binomial_of_not_le (mt mem_subindices.mpr hβ), zero_smul])]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [add_comm α (unitIndex i), add_tsub_assoc_of_le (mem_subindices.mp hβ), add_comm]
  · rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun β _ => β + unitIndex i) ?_ ?_ ?_ ?_
    · intro β hβ
      exact Finset.mem_filter.mpr ⟨mem_subindices.mpr
        (add_le_add_left (mem_subindices.mp hβ) _), (unitIndex_le _ _).mp le_add_self⟩
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro β hβ
      obtain ⟨hb, hi⟩ := Finset.mem_filter.mp hβ
      exact ⟨β - unitIndex i, mem_subindices.mpr (tsub_le_iff_right.mpr (mem_subindices.mp hb)),
        tsub_add_cancel_of_le ((unitIndex_le _ _).mpr hi)⟩
    · intro β _
      rw [add_tsub_cancel_right, add_tsub_add_eq_tsub_right]

end Curvature.Mixed
