import Curvature.Registration.Prefix.Slots.Fields

/-!
# Homogeneous polynomials in ordered connection entries

For `jet:slot`, index a polynomial by its weight minus one. Its
generators have a spatial derivative word acting on a connection
entry. The parameter `all` allows the temporal connection itself
only in the larger class used to control errors.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


/-- A term in `Poly all n` has weight n+1. -/
inductive Poly (all : Bool) : ℕ → Field.{u} → Prop
  | zero (n : ℕ) : Poly all n 0
  | entry {n : ℕ} (w : Word n) (i j k : Slot) (hi : all = true ∨ i ≠ 0) :
      Poly all n (A w i j k)
  | add {n : ℕ} {f g : Field.{u}} : Poly all n f → Poly all n g → Poly all n (f + g)
  | scale {n : ℕ} {f : Field.{u}} (c : ℝ) : Poly all n f → Poly all n (c • f)
  | mul {m n : ℕ} {f g : Field.{u}} : Poly all m f → Poly all n g → Poly all (m+n+1) (f*g)

variable {all : Bool} {m n : ℕ} {f g : Field.{u}}

namespace Poly

theorem neg (h : Poly all n f) : Poly all n (-f) := by simpa using h.scale (-1)

theorem sub (h : Poly all n f) (k : Poly all n g) : Poly all n (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {ι : Type*} [Fintype ι] {F : ι → Field.{u}} (h : ∀ i, Poly all n (F i)) :
    Poly all n (∑ i, F i) := by
  classical
  suffices ∀ S : Finset ι, Poly all n (∑ i ∈ S, F i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i S hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem smooth (h : Poly all n f) : Smooth f := by
  induction h with
  | zero => exact smooth_zero
  | entry => exact A_smooth _ _ _ _
  | add _ _ h k => exact h.add k
  | scale c _ h => exact h.smul c
  | mul _ _ h k => exact h.mul k

theorem full (h : Poly all n f) : Poly true n f := by
  induction h with
  | zero => exact .zero _
  | entry => exact .entry _ _ _ _ (.inl rfl)
  | add _ _ h k => exact h.add k
  | scale c _ h => exact h.scale c
  | mul _ _ h k => exact h.mul k

theorem spatial (h : Poly all n f) (i : Spatial) : Poly all (n+1) (d i.succ f) := by
  induction h with
  | zero => rw [d_zero]; exact .zero _
  | entry w a b c ha => rw [← A_succ]; exact .entry _ _ _ _ ha
  | add h k h' k' => rw [d_add _ h.smooth k.smooth]; exact h'.add k'
  | scale c h h' => rw [d_smul _ c h.smooth]; exact h'.scale c
  | @mul m n f g h k h' k' =>
    rw [d_mul _ h.smooth k.smooth]
    have hh := h'.mul k
    rw [show m+1+n+1 = m+n+1+1 by omega] at hh
    exact hh.add (h.mul k')

end Poly

/-- At most one differentiated temporal factor. An allowed temporal
factor differentiates only a spatial connection entry. -/
inductive Mixed : ℕ → Field.{u} → Prop
  | ordinary {n : ℕ} {f : Field.{u}} : Poly true n f → Mixed n f
  | temporal {n : ℕ} (w : Word n) (i : Spatial) (j k : Slot) : Mixed (n+1) (TA w i j k)
  | add {n : ℕ} {f g : Field.{u}} : Mixed n f → Mixed n g → Mixed n (f+g)
  | scale {n : ℕ} {f : Field.{u}} (c : ℝ) : Mixed n f → Mixed n (c • f)
  | mul {m n : ℕ} {f g : Field.{u}} : Poly true m f → Mixed n g → Mixed (m+n+1) (f*g)

namespace Mixed

theorem smooth (h : Mixed n f) : Smooth f := by
  induction h with
  | ordinary h => exact h.smooth
  | temporal => exact TA_smooth _ _ _ _
  | add _ _ h k => exact h.add k
  | scale c _ h => exact h.smul c
  | mul h _ k => exact h.smooth.mul k

theorem sum {ι : Type*} [Fintype ι] {F : ι → Field.{u}} (h : ∀ i, Mixed n (F i)) :
    Mixed n (∑ i, F i) := by
  classical
  suffices ∀ S : Finset ι, Mixed n (∑ i ∈ S, F i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .ordinary (.zero _)
  | @insert i S hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem mul_right (h : Mixed m f) (k : Poly true n g) : Mixed (m+n+1) (f*g) := by
  rw [Nat.add_comm m n,mul_comm]
  exact .mul k h

theorem spatial (h : Mixed n f) (i : Spatial) : Mixed (n+1) (d i.succ f) := by
  induction h with
  | ordinary h => exact .ordinary (h.spatial i)
  | temporal => rw [← TA_succ]; exact .temporal _ _ _ _
  | add h k h' k' => rw [d_add _ h.smooth k.smooth]; exact h'.add k'
  | scale c h h' => rw [d_smul _ c h.smooth]; exact h'.scale c
  | @mul m n f g h k k' =>
    rw [d_mul _ h.smooth k.smooth]
    have hh := Mixed.mul (h.spatial i) k
    rw [show m+1+n+1 = m+n+1+1 by omega] at hh
    exact hh.add (Mixed.mul (m := m) (n := n+1) h k')

end Mixed
end Curvature.Registration.Prefix.Slots
