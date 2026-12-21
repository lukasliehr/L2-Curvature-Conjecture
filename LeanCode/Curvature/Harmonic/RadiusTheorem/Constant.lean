import Curvature.Harmonic.RadiusTheorem.Sequence

/-!
# The constant in the harmonic radius theorem

For `sc:harmonic:radius-theorem`, take the least successful denominator
on the small carriers. Thus neither the definition of the constant nor
its value depends on the universe of a later manifold.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Harmonic.RadiusTheorem
open LimitNotation

abbrev Parameters := Ioi (0 : ℝ) × Ioc (0 : ℝ) ε₁

open Classical in
def firstIndex (a : Parameters) : ℕ := Nat.find (exists_normalized a.1.property a.2.property)

theorem firstIndex_spec (a : Parameters) :
    Normalized.{0} a.1.val a.2.val (1 / ((firstIndex a:ℝ) + 1)) := by
  classical
  exact Nat.find_spec (exists_normalized a.1.property a.2.property)

theorem firstIndex_le (a : Parameters) {m : ℕ}
    (h : Normalized.{0} a.1.val a.2.val (1 / ((m:ℝ)+1))) : firstIndex a ≤ m := by
  classical
  exact Nat.find_min' (exists_normalized a.1.property a.2.property) h

def constant (a : Parameters) : Ioc (0:ℝ) 1 :=
  ⟨1 / ((firstIndex a:ℝ)+1), by positivity,
    div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩

theorem normalized_small (a : Parameters) :
    Normalized.{0} a.1.val a.2.val (constant a).val := firstIndex_spec a

end Curvature.Harmonic.RadiusTheorem
