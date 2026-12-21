import Curvature.Registration.Prefix.Slots.Products
import Mathlib.Data.Set.Finite.List

/-!
# Numerical constants for finite lists of slot errors

For `jet:slot`, take one upper bound over the bounded-length words and
the finite component indices. This is done before any selection of
a reference slab, member or point.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


open MeasureTheory
open Harmonic (X)

def Controls (n : ℕ) (K B : ℝ) (f : Field.{u}) :=
  Smooth f ∧ ∀ (R : UnitSlab.{u} true) (t : ℝ) (μ : Measure X) (D : ℕ → ℝ),
    Slice R t μ n D K → eLpNorm (onSlice f R t) 3 μ ≤ ENNReal.ofReal (B*D n)

variable {n : ℕ} {K B B' : ℝ} {f : Field.{u}}

theorem Controls.mono (h : Controls n K B f) (hle : B ≤ B') : Controls n K B' f := by
  refine ⟨h.1,fun R t μ D hs => (h.2 R t μ D hs).trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (hs.nonnegative n le_rfl))

theorem controlled (hK : 1 ≤ K) (hn : 1 ≤ n) (h : Error n f) :
    ∃ B, Controls n K B f := by
  obtain ⟨B,_,hb⟩ := h.cost hn K hK
  exact ⟨B,h.smooth,fun R t μ D hs => hb R t μ n D hs le_rfl⟩

theorem finite_upper {α : Type*} [Finite α] (u : α → ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a, u a ≤ B := by
  obtain ⟨b,hb⟩ := (Set.finite_range u).bddAbove
  exact ⟨max 1 b,le_max_left _ _,fun i => (hb (mem_range_self i)).trans (le_max_right _ _)⟩

theorem joint_control {α : Type*} [Finite α] {f : α → Field.{u}}
    (hK : 1 ≤ K) (hn : 1 ≤ n) (h : ∀ i, Error n (f i)) :
    ∃ B, 1 ≤ B ∧ ∀ i, Controls n K B (f i) := by
  choose b hb using fun i => controlled hK hn (h i)
  obtain ⟨B,hB,he⟩ := finite_upper b
  exact ⟨B,hB,fun i => (hb i).mono (he i)⟩

abbrev Short (j : ℕ) := {l : List Slot // l.length ≤ j}

instance (j : ℕ) : Finite (Short j) := (List.finite_length_le Slot j).to_subtype

end Curvature.Registration.Prefix.Slots
