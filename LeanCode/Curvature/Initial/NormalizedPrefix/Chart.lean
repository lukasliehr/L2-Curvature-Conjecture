import Curvature.Initial.Continuity.Rotation
import Curvature.Initial.Local.Rotations

/-!
# An orthogonal chart of the rotation cover

Definition `st:fm067-1:graph-prefix`. The chosen axes come from a
chart at one of its directions. An additional constant change of the
two horizontal coordinates can have either orientation.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NormalizedPrefix
open Local (RotationCover)
open Continuity.Rotation (horizontal block)
open RicciCoordinates (Mat)
open Angular (Sphere)
open Sobolev (axis)

def Axes (Q : Mat 3) : Prop :=
  ∃ (n : ℕ) (R : RotationCover (Fin (n+1))), R.Extended ∧
    ∃ (i : Fin (n+1)) (w₀ : Sphere), w₀ ∈ R.U i ∧
      (Q = R.Q i w₀.val ∨ ∃ P : Mat 2, Pᵀ * P = 1 ∧ Q = R.Q i w₀.val * block P)

namespace Axes

theorem orthogonal {Q : Mat 3} (h : Axes Q) : Qᵀ * Q = 1 := by
  obtain ⟨_,R,_,i,w₀,hw,hQ⟩ := h
  have he := (R.valid i w₀ hw).1
  rcases hQ with rfl | ⟨P,hP,rfl⟩
  · exact he
  exact (horizontal hP he).1

variable {ι : Type*} [Fintype ι] [Nonempty ι]
    {R : RotationCover ι} {i : ι} {w₀ : Sphere}

theorem chart {Q : Mat 3} (hR : R.Extended) (hw : w₀ ∈ R.U i)
    (hQ : Q = R.Q i w₀.val ∨ ∃ P : Mat 2, Pᵀ * P = 1 ∧ Q = R.Q i w₀.val * block P) :
    Axes Q := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  let e : ι ≃ Fin (n+1) := Fintype.equivFinOfCardEq hn
  let R' : RotationCover (Fin (n+1)) := {
    U := fun j => R.U (e.symm j)
    Q := fun j => R.Q (e.symm j)
    open_set := fun j => R.open_set _
    cover := fun w => by
      obtain ⟨k,hk⟩ := R.cover w
      exact ⟨e k,by simpa using hk⟩
    valid := fun j => R.valid _
    smooth := fun j => R.smooth _ }
  refine ⟨n,R',fun j => hR (e.symm j),e i,w₀,?_,?_⟩
  · simpa only [R',Equiv.symm_apply_apply] using hw
  · simpa only [R',Equiv.symm_apply_apply] using hQ

theorem of_cover (hR : R.Extended) (hw : w₀ ∈ R.U i) :
    Axes (R.Q i w₀.val) := chart hR hw (.inl rfl)

theorem of_horizontal (hR : R.Extended) (hw : w₀ ∈ R.U i)
    {P : Mat 2} (hP : Pᵀ * P = 1) :
    Axes (R.Q i w₀.val * block P) := chart hR hw (.inr ⟨P,hP,rfl⟩)

end Axes
end Curvature.Initial.NormalizedPrefix
