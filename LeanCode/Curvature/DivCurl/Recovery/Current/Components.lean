import Curvature.DivCurl.Notation.Components

/-!
# Components for intrinsic recovery

Steps 2 and 3 of `st:a21-intrinsic-recovery:bounds`. The chosen slot
`s` is the input, with all remaining slots in their original order.
In the application to a jet of the second form, `s` is its first
original slot, following all the old derivative directions.
-/

open Module

noncomputable section

namespace Curvature.DivCurl.Recovery.Current

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

def P (s : Fin (n+1)) (e : Basis Spatial ℝ V) (Z : Tensor V 0 (n+2))
    (a j : Spatial) (I : Fin n → Spatial) : ℝ :=
  Tensor.components e 0 (n+2) Z
    (Fin.elim0, Fin.cons a (s.insertNth (α := fun _ => Spatial) j I))

def D (s : Fin (n+1)) (e : Basis Spatial ℝ V) (Z : Tensor V 0 (n+2))
    (I : Fin n → Spatial) : ℝ :=
  ∑ a, P s e Z a a I

def H (s : Fin (n+1)) (e : Basis Spatial ℝ V) (Z : Tensor V 0 (n+2))
    (a j : Spatial) (I : Fin n → Spatial) : ℝ :=
  P s e Z a j I - P s e Z j a I

end Curvature.DivCurl.Recovery.Current
