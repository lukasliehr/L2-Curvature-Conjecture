import Curvature.Wave.Multipliers.Inverse
import Curvature.Wave.Multipliers.Compatibility

/-!
# Euclidean Sobolev multipliers

`st:a3-linear-wave:multipliers`. Use the real Sobolev spaces and the
Euclidean operator norm. The multiplication, weak Leibniz and time
derivative assertions use the same coefficient slices. The inverse
estimates hold at both time faces, with no derivative loss.

* `partial_bound`, `mulH_bound` and `product_rule` are the spatial estimates.
* `multiplication_smooth` and `multiplication_ae` identify every derivative
  in operator norm by its physical action.
* `inverse_smooth`, `inverse_formula`, `inverse_bound` and
  `inverse_boundedMixed` give the corresponding inverse field.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Wave.Multipliers
open Sobolev

variable {d q m : ℕ} {a : Point d → Operator q} {T t M : ℝ}

/-- The specific square sum of the derivative slots used in the energy estimate. -/
theorem partialSlot_bounds (u : H d q m) :
    (∑ α ∈ indices d m, ‖partialSlot m α u‖^2) ≤ ‖u‖^2 ∧
    ‖u‖^2 ≤ D d m ^ 2 * ∑ α ∈ indices d m, ‖partialSlot m α u‖^2 := by
  rw [D_sq]
  exact Hs.real_integer_norm_bounds (g := fun α => partialSlot m α u)
    (fun _ ha => partialSlot_weak ha u)

variable (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (Wave.slab T)) (hb : BoundedMixed T a)

/-- The operator curve for each time derivative of the coefficient. -/
def multiplication (m k : ℕ) (t : ℝ) : H d q m →L[ℝ] H d q m :=
  mulH m (hb.curve hT ha m k t)

theorem multiplication_ae (m k : ℕ) (ht : t ∈ Icc 0 T) (u : H d q m) :
    (physical m (multiplication hT ha hb m k t u) : Eucl d → Eucl q) =ᵐ[volume]
      (fun x => timePartial T k a (t,x) (physical m u x)) := by
  have he := mulH_ae (hb.curve hT ha m k t) u
  rw [hb.field_curve hT ha m k ht] at he
  exact he

theorem multiplication_zero (m : ℕ) (ht : t ∈ Icc 0 T) (u : H d q m) :
    (physical m (multiplication hT ha hb m 0 t u) : Eucl d → Eucl q) =ᵐ[volume]
      (fun x => a (t,x) (physical m u x)) := by
  simpa only [timePartial, iteratedDerivWithin_zero] using multiplication_ae hT ha hb m 0 ht u

/-- The factor M may be the maximum on this time slice alone. -/
theorem multiplication_bound (m : ℕ) (ht : t ∈ Icc 0 T)
    (hM : ∀ α ∈ indices d m, ∀ x, ‖Mixed.derivs axis α (fun y => a (t,y)) x‖ ≤ M)
    (u : H d q m) :
    ‖multiplication hT ha hb m 0 t u‖ ≤ P d m * M * ‖u‖ := by
  have hn : ‖hb.curve hT ha m 0 t‖ ≤ M := by
    rw [smoothBounded.norm_le, hb.field_zero hT ha m ht]
    exact fun α => hM α.val α.property
  exact (mulH_bound _ u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (P_nonneg _ _)) (norm_nonneg _))

/-- Smoothness in the operator norm, with all within-time derivatives. -/
theorem multiplication_smooth (m : ℕ) :
    ContDiffOn ℝ ∞ (multiplication hT ha hb m 0) (Icc 0 T) ∧
    ∀ k : ℕ, ∀ t ∈ Icc 0 T, iteratedDerivWithin k (multiplication hT ha hb m 0)
      (Icc 0 T) t = multiplication hT ha hb m k t :=
  time_multipliers (E := Operator q) (Y := H d q m →L[ℝ] H d q m) (m := m) hT ha hb (mulH (d := d) (q := q) m)

end Curvature.Wave.Multipliers
