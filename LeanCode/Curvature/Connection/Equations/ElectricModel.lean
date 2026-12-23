import Curvature.Connection.Classes.Model

/-!
# Coefficients that do not depend on the frame

For `st:massless-baseline:electric-skew` and `st:massless-baseline:box-Delta-prop`. The relations
of a frame algebra are equations, so a formula that holds in the product of a family of frame
algebras has one list of real coefficients, and the projections carry this list to every member.
-/

noncomputable section

namespace Curvature.Connection

universe u v

namespace FrameAlgebra

variable {ι : Type v} {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra ℝ (B i)]
    (E : ∀ i, FrameAlgebra (B i))

/-- An element of the span of finitely many families has one coefficient function in the product. -/
theorem exists_coefficients {α : Type*} [Fintype α] (w : α → ∀ i, B i) {x : ∀ i, B i}
    (hx : x ∈ Submodule.span ℝ (Set.range w)) :
    ∃ c : α → ℝ, ∀ i, x i = ∑ h, c h • w h i := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  refine ⟨c,fun i => ?_⟩
  rw [← hc,Finset.sum_apply]
  rfl

/-- One coefficient function for a class in a product of frame algebras. -/
theorem exists_values {S : Family} {x : ∀ i, B i} (hx : x ∈ (pi E).cls ℝ S) :
    ∃ c : S.Index → ℝ, ∀ i, x i = ∑ h, c h • (E i).value S h := by
  obtain ⟨c,hc⟩ := exists_coefficients ((pi E).value S) hx
  exact ⟨c,fun i => (hc i).trans (Finset.sum_congr rfl fun h _ =>
    congrArg (c h • ·) ((proj E i).value S h))⟩

end FrameAlgebra

/-- A frame algebra that satisfies the vacuum equations. -/
structure VacuumFrame where
  carrier : Type u
  [ring : CommRing carrier]
  [algebra : Algebra ℝ carrier]
  frame : FrameAlgebra carrier
  vacuum : frame.Vacuum

attribute [instance] VacuumFrame.ring VacuumFrame.algebra

/-- The product of all vacuum frames in one universe. -/
def allVacuum : FrameAlgebra (∀ m : VacuumFrame.{u}, m.carrier) := .pi fun m => m.frame

theorem allVacuum_vacuum : allVacuum.{u}.Vacuum := .pi fun m => m.vacuum

def VacuumFrame.proj (m : VacuumFrame.{u}) : Hom allVacuum.{u} m.frame := FrameAlgebra.proj _ m

end Curvature.Connection
