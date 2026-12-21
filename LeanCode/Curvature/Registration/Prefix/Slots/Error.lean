import Curvature.Registration.Prefix.Slots.Leading

/-!
# Terms in a remainder at a derivative slot

For `jet:slot`, the remainder terms are sums of differentiated
spatial errors and products with at least two factors.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


inductive Error : ℕ → Field.{u} → Prop
  | zero (n : ℕ) : Error n 0
  | linear {n : ℕ} (a : Slot) (w : Word n) (i : Spatial) (b c : Slot) :
      Error n (d a (residual w i b c))
  | product {m n : ℕ} {f g : Field.{u}} : Mixed m f → Mixed n g → Error (m+n) (f*g)
  | add {n : ℕ} {f g : Field.{u}} : Error n f → Error n g → Error n (f + g)
  | scale {n : ℕ} {f : Field.{u}} (c : ℝ) : Error n f → Error n (c • f)

variable {m n : ℕ} {f g : Field.{u}}

theorem Error.neg (h : Error n f) : Error n (-f) := by simpa using h.scale (-1)

theorem Error.sub (h : Error n f) (k : Error n g) : Error n (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Error.sum {ι : Type*} [Fintype ι] {F : ι → Field.{u}} (h : ∀ i, Error n (F i)) :
    Error n (∑ i, F i) := by
  classical
  suffices ∀ S : Finset ι, Error n (∑ i ∈ S, F i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i S hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Error.smooth (h : Error n f) : Smooth f := by
  induction h with
  | zero => exact smooth_zero
  | linear => exact (residual_smooth _ _ _ _).d _
  | product h k => exact h.smooth.mul k.smooth
  | add _ _ h k => exact h.add k
  | scale c _ h => exact h.smul c

end Curvature.Registration.Prefix.Slots
