import Curvature.Connection.Classes.Model
import Curvature.Connection.Classes.Calculus

/-!
# Counted lists of signed products

The count in Proposition `st:connection:A0`(c). A signed list records tagged
indices with signs. An element is counted by `N` when it is the sum of the
signed values of a list of length at most `N`. Sums add the counts and
products multiply them, so a matrix product with four middle indices costs a
factor four and a commutator a factor eight.
-/

open Matrix
noncomputable section

namespace Curvature.Connection

/-- Finite lists of signed tagged indices. -/
abbrev SignedList (S : Family) := List (ℤˣ × S.Index)

namespace FrameAlgebra

open Family

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B) {S S' : Family}

/-- The sum of the signed values in a list. -/
def signed (L : SignedList S) : B := (L.map fun x => ((x.1 : ℤ) : B) * E.value S x.2).sum

theorem signed_cons (x : ℤˣ × S.Index) (L : SignedList S) :
    E.signed (x :: L) = ((x.1 : ℤ) : B) * E.value S x.2 + E.signed L := rfl

theorem signed_append (L L' : SignedList S) : E.signed (L ++ L') = E.signed L + E.signed L' := by
  simp only [signed, List.map_append, List.sum_append]

theorem signed_mem (L : SignedList S) : E.signed L ∈ E.cls ℝ S := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  rw [← zsmul_eq_mul]
  exact Submodule.smul_of_tower_mem _ _ (E.value_mem ℝ S y.2)

/-- An element with a signed list of length at most `N`. -/
def Counted (N : ℕ) (S : Family) (x : B) : Prop :=
  ∃ L : SignedList S, L.length ≤ N ∧ E.signed L = x

variable {E} {N N' : ℕ} {x y : B}

namespace Counted

theorem value (h : S.Index) : E.Counted 1 S (E.value S h) := ⟨[(1, h)], le_rfl, by simp [signed]⟩

theorem zero : E.Counted 0 S 0 := ⟨[], le_rfl, rfl⟩

theorem mono (h : E.Counted N S x) (hN : N ≤ N') : E.Counted N' S x := by
  obtain ⟨L, hL, rfl⟩ := h
  exact ⟨L, hL.trans hN, rfl⟩

theorem add (h : E.Counted N S x) (h' : E.Counted N' S y) : E.Counted (N + N') S (x + y) := by
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨L', hL', rfl⟩ := h'
  exact ⟨L ++ L', by rw [List.length_append]; exact Nat.add_le_add hL hL', E.signed_append L L'⟩

theorem neg (h : E.Counted N S x) : E.Counted N S (-x) := by
  obtain ⟨L, hL, rfl⟩ := h
  refine ⟨L.map fun x => (-x.1, x.2), by rwa [List.length_map], ?_⟩
  induction L with
  | nil => simp [signed]
  | cons x L ih =>
    rw [List.map_cons, signed_cons, signed_cons, ih ((Nat.le_succ _).trans hL)]
    push_cast
    ring

theorem sub (h : E.Counted N S x) (h' : E.Counted N' S y) : E.Counted (N + N') S (x - y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem two (h : E.Counted N S x) : E.Counted (2 * N) S (2 * x) := by
  rw [two_mul, two_mul]
  exact h.add h

theorem sum {k : ℕ} {f : Fin k → B} (h : ∀ i, E.Counted N S (f i)) :
    E.Counted (k * N) S (∑ i, f i) := by
  induction k with
  | zero => simpa using zero
  | succ k ih =>
    rw [Fin.sum_univ_succ, Nat.succ_mul, Nat.add_comm]
    exact (h 0).add (ih fun i => h i.succ)

theorem mul (h : E.Counted N S x) (h' : E.Counted N' S' y) :
    E.Counted (N * N') (S * S') (x * y) := by
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨L', hL', rfl⟩ := h'
  have hs (z : ℤˣ × S.Index) (L' : SignedList S') :
      E.signed (L'.map fun w => ((z.1 * w.1, (z.2, w.2)) : ℤˣ × (S * S').Index)) =
        ((z.1 : ℤ) : B) * E.value S z.2 * E.signed L' := by
    induction L' with
    | nil => simp [signed]
    | cons w L' ih =>
      rw [List.map_cons, signed_cons, signed_cons, ih]
      change (((z.1 * w.1 : ℤˣ) : ℤ) : B) * (E.value S z.2 * E.value S' w.2) + _ = _
      push_cast
      ring
  refine ⟨L.flatMap fun z => L'.map fun w => (z.1 * w.1, (z.2, w.2)), ?_, ?_⟩
  · have he : (L.flatMap fun z => L'.map fun w =>
        ((z.1 * w.1, (z.2, w.2)) : ℤˣ × (S * S').Index)).length = L.length * L'.length := by
      simp [List.length_flatMap]
    rw [he]
    exact Nat.mul_le_mul hL hL'
  · clear hL
    induction L with
    | nil => simp [signed]
    | cons z L ih =>
      rw [List.flatMap_cons, signed_append, hs, ih, signed_cons]
      ring

/-- Relabel the generators. -/
theorem of_family (h : E.Counted N S x) (hS : E.family S ⊆ E.family S') : E.Counted N S' x := by
  obtain ⟨L, hL, rfl⟩ := h
  choose f hf using fun h => hS ⟨h, rfl⟩
  refine ⟨L.map fun x => (x.1, f x.2), by rwa [List.length_map], ?_⟩
  rw [signed, signed, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => by
    rw [Function.comp_apply, hf])

/-- Entries of a matrix product. -/
theorem matrix_mul {U V : Mat₄ B} (hU : ∀ u v, E.Counted N S (U u v))
    (hV : ∀ u v, E.Counted N' S' (V u v)) (u v : Fin 4) :
    E.Counted (4 * (N * N')) (S * S') ((U * V) u v) := by
  rw [Matrix.mul_apply]
  exact sum fun m => (hU u m).mul (hV m v)

/-- Entries of a commutator. -/
theorem lie {U V : Mat₄ B} (hU : ∀ u v, E.Counted N S (U u v))
    (hV : ∀ u v, E.Counted N' S' (V u v)) (u v : Fin 4) :
    E.Counted (8 * (N * N')) (S * S') (⁅U, V⁆ u v) := by
  have h : ⁅U, V⁆ u v = (U * V) u v - ∑ m, U m v * V u m := by
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply (M := V)]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun m _ => mul_comm _ _)
  rw [h]
  exact ((matrix_mul hU hV u v).sub (sum fun m => (hU m v).mul (hV u m))).mono (by omega)

end Counted

theorem family_left : E.family S ⊆ E.family (S + S') := by
  rw [E.family_union]
  exact Set.subset_union_left
theorem family_right : E.family S' ⊆ E.family (S + S') := by
  rw [E.family_union]
  exact Set.subset_union_right

end FrameAlgebra

namespace Hom

variable {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B']
    {E : FrameAlgebra B} {E' : FrameAlgebra B'} (φ : Hom E E')

/-- Morphisms preserve sums of signed lists. -/
theorem signed {S : Family} (L : SignedList S) : φ.map (E.signed L) = E'.signed L := by
  rw [FrameAlgebra.signed, FrameAlgebra.signed, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => by
    rw [Function.comp_apply, map_mul, map_intCast, φ.value])

end Hom
end Curvature.Connection
