import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt

/-!
# Numerical choices used in the preparation

Remark 137.30 (`st:ff208-1:choice`). The choice principle is stated for
dependent families over arbitrary types. The second form chooses all
the dependent fields of a tuple at once. No regularity of the chosen
functions in the index is asserted. The numerical facts are those on
square roots, the exponential, the number `π` and powers of two.
-/

open Real
noncomputable section

namespace Curvature.Introduction.Assembly

universe u v w

/-- Choice for a family of predicates on a dependent family of types. -/
theorem choose_family {X : Sort u} {Y : X → Sort v} {P : ∀ x, Y x → Prop}
    (h : ∀ x, ∃ y, P x y) : ∃ f : ∀ x, Y x, ∀ x, P x (f x) :=
  Classical.axiomOfChoice h

/-- All fields of a dependent pair are chosen by one function. Iterating
the type of the second field covers tuples of any length. -/
theorem choose_fields {X : Sort u} {Y : X → Type v} {Z : ∀ x, Y x → Type w}
    {P : ∀ x (y : Y x), Z x y → Prop} (h : ∀ x, ∃ y z, P x y z) :
    ∃ f : ∀ x, (y : Y x) × Z x y, ∀ x, P x (f x).1 (f x).2 := by
  choose y z hz using h
  exact ⟨fun x => ⟨y x,z x⟩,hz⟩

/-- A natural number and a power of two above a given real number. -/
theorem numerical_bounds (b : ℝ) : (∃ i : ℕ, b < i) ∧ ∃ j : ℕ, b < 2 ^ j :=
  ⟨exists_nat_gt b,pow_unbounded_of_one_lt b one_lt_two⟩

theorem sqrt_facts (x : ℝ) : (0 < x → 0 < √x) ∧ (1 ≤ x → 1 ≤ √x) :=
  ⟨Real.sqrt_pos_of_pos,Real.one_le_sqrt.mpr⟩

theorem exp_facts (x y : ℝ) :
    0 < exp x ∧ (x ≤ y → exp x ≤ exp y) ∧ (0 ≤ x → 1 ≤ exp x) :=
  ⟨Real.exp_pos x,Real.exp_le_exp_of_le,Real.one_le_exp_iff.mpr⟩

theorem pi_facts : 3 < π ∧ π < 4 := ⟨Real.pi_gt_three,Real.pi_lt_four⟩

/-- The operator norm of a continuous multilinear map on finitely many
normed spaces, with values in any real normed space. -/
theorem multilinear_bound {κ : Type*} [Fintype κ] {V : κ → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : ContinuousMultilinearMap ℝ V W) (v : ∀ i, V i) : ‖L v‖ ≤ ‖L‖ * ∏ i, ‖v i‖ :=
  L.le_opNorm v

end Curvature.Introduction.Assembly
