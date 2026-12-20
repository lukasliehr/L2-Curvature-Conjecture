import Curvature.Sobolev.WeakFourier
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Exact multi-index coefficients of the Sobolev norm

In `sc:fourier:plancherel` (c) the exponent on the constant summand is
`m - |α|`. We use `none` for that slot in the multinomial identity. The
other slots are precisely the spatial coordinates, indexed by `some j`.
-/

noncomputable section

open Finset
open scoped Real

namespace Curvature.Sobolev
variable {d m : ℕ}

private def dropConstant (a : Option (Fin d) → ℕ) : MultiIndex d := fun j ↦ a (some j)

private def insertConstant (m : ℕ) (α : MultiIndex d) : Option (Fin d) → ℕ :=
  fun i ↦ i.elim (m - ∑ j, α j) α

private theorem slot_sum {a : Option (Fin d) → ℕ} (ha : a ∈ univ.piAntidiag m) :
    a none + ∑ j, dropConstant a j = m := by
  simpa only [Fintype.sum_option, dropConstant] using (mem_piAntidiag.mp ha).1

private theorem restore_constant {a : Option (Fin d) → ℕ} (ha : a ∈ univ.piAntidiag m) :
    insertConstant m (dropConstant a) = a := by
  ext i
  cases i with
  | none => exact Nat.sub_eq_of_eq_add (slot_sum ha).symm
  | some => rfl

private theorem drop_inj (m d : ℕ) :
    Set.InjOn (dropConstant (d := d)) (↑((univ : Finset (Option (Fin d))).piAntidiag m)) := by
  intro a ha b hb he
  exact (restore_constant ha).symm.trans
    ((congrArg (insertConstant m) he).trans (restore_constant hb))

/-- The complete finite set of spatial multi-indices of total degree at most m. -/
def indices (d m : ℕ) : Finset (MultiIndex d) :=
  (univ.piAntidiag m).image dropConstant

@[simp] theorem mem_indices {α : MultiIndex d} :
    α ∈ indices d m ↔ ∑ j, α j ≤ m := by
  rw [indices, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← slot_sum ha]
    exact Nat.le_add_left _ _
  · intro h
    refine ⟨insertConstant m α, mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ mem_univ _⟩, rfl⟩
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel h

/-- The positive integer coefficient of an unweighted squared derivative norm. -/
def coefficient (m : ℕ) (α : MultiIndex d) : ℕ :=
  Nat.multinomial univ (insertConstant m α)

theorem coefficient_pos (m : ℕ) (α : MultiIndex d) : 0 < coefficient m α :=
  Nat.multinomial_pos _ _

theorem coefficient_factorial {α : MultiIndex d} (h : α ∈ indices d m) :
    coefficient m α = m.factorial /
      ((m - ∑ j, α j).factorial * ∏ j, (α j).factorial) := by
  have he := Nat.multinomial_spec univ (insertConstant m α)
  rw [Fintype.sum_option, Fintype.prod_option] at he
  simp only [insertConstant, Option.elim_some, Option.elim_none, Nat.sub_add_cancel
    (mem_indices.mp h)] at he
  exact Nat.eq_div_of_mul_eq_right (by positivity) he

/-- The version of the multinomial theorem with one constant summand. -/
theorem one_add_sum_pow (m : ℕ) (z : Fin d → ℝ) :
    (1 + ∑ j, z j) ^ m =
      ∑ α ∈ indices d m, (coefficient m α : ℝ) * ∏ j, z j ^ α j := by
  let a : Option (Fin d) → ℝ := fun i ↦ i.elim 1 z
  have he : 1 + ∑ j, z j = ∑ i, a i := (Fintype.sum_option a).symm
  rw [he, sum_pow_eq_sum_piAntidiag, indices, sum_image (drop_inj m d)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [coefficient, restore_constant hk, Fintype.prod_option]
  simp [a, dropConstant]

theorem coefficient_sum (d m : ℕ) :
    ∑ α ∈ indices d m, (coefficient m α : ℝ) = ((d : ℝ) + 1) ^ m := by
  simpa [add_comm] using (one_add_sum_pow m (fun _ : Fin d ↦ (1 : ℝ))).symm

theorem coefficient_le {α : MultiIndex d} (h : α ∈ indices d m) :
    (coefficient m α : ℝ) ≤ ((d : ℝ) + 1) ^ m :=
  (single_le_sum (f := fun a ↦ (coefficient m a : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) h).trans_eq
    (coefficient_sum d m)

/-- The Fourier multiplier `(2π i ξ)^α`. -/
def multiSymbol (α : MultiIndex d) (ξ : Domain d) : ℂ :=
  ∏ j, (2 * π * Complex.I * Complex.ofReal (ξ j)) ^ α j

private theorem prod_repetitions {ι : Type*} (l : List ι) (a : ι → ℕ) (z : ι → ℂ) :
    (l.flatMap (fun j ↦ List.replicate (a j) (z j))).prod = (l.map fun j ↦ z j ^ a j).prod := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.flatMap_cons, List.prod_append, List.prod_replicate,
      ih, List.map_cons, List.prod_cons]

theorem symbol_coordinates (α : MultiIndex d) (ξ : Domain d) :
    symbol (coordinateDirections α) ξ = multiSymbol α ξ := by
  simp only [symbol, coordinateDirections, List.map_flatMap, List.map_replicate,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  rw [prod_repetitions (List.finRange d) α
    (fun j ↦ 2 * π * Complex.I * Complex.ofReal (ξ j)),
    ← List.prod_toFinset _ (List.nodup_finRange d), List.toFinset_finRange]
  rfl

theorem norm_multiSymbol_sq (α : MultiIndex d) (ξ : Domain d) :
    ‖multiSymbol α ξ‖ ^ 2 = ∏ j, ((2 * π * ξ j) ^ 2) ^ α j := by
  rw [multiSymbol, norm_prod, ← prod_pow]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [norm_pow, ← pow_mul', pow_mul]
  congr 1
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The exact identity of `sc:fourier:plancherel` (c), before integration. -/
theorem weight_multinomial (m : ℕ) (ξ : Domain d) :
    weight ξ ^ (2 * m) =
      ∑ α ∈ indices d m, (coefficient m α : ℝ) * ‖multiSymbol α ξ‖ ^ 2 := by
  rw [pow_mul, weight_sq_coordinates, one_add_sum_pow]
  simp_rw [norm_multiSymbol_sq]

theorem norm_multiSymbol_le {α : MultiIndex d} (ha : α ∈ indices d m) (ξ : Domain d) :
    ‖multiSymbol α ξ‖ ≤ weight ξ ^ m := by
  have h1 : (1 : ℝ) ≤ coefficient m α := by exact_mod_cast coefficient_pos m α
  have he : ‖multiSymbol α ξ‖ ^ 2 ≤ (weight ξ ^ m) ^ 2 := by
    rw [← pow_mul', weight_multinomial]
    exact (le_mul_of_one_le_left (sq_nonneg _) h1).trans
      (single_le_sum (f := fun a ↦ (coefficient m a : ℝ) * ‖multiSymbol a ξ‖ ^ 2)
        (fun _ _ ↦ by positivity) ha)
  exact le_of_sq_le_sq he (pow_nonneg (weight_pos ξ).le _)

end Curvature.Sobolev
