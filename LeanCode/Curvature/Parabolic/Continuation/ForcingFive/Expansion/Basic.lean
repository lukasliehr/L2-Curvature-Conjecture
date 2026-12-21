import Curvature.Parabolic.Continuation.GraphEquation.Exterior
import Curvature.Parabolic.Continuation.Ordered

/-!
# Single terms in the ordered derivative expansion

In `st:strip:forcing-five`, a term consists of one mixed derivative
of a coefficient and an ordered list of differentiated slope entries.
The zeroth spatial derivative of a slope is allowed.
-/

open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive.Expansion

open Graph (Plane)
open Graph.Coefficient (Source)
open Sobolev (axis classicalGradient directional)

abbrev Label := Option (Fin 2 × Fin 2)
abbrev Family := Label → Source → ℝ

inductive Letter where
  | y (i : Fin 2)
  | z
  | p (i : Fin 2)

def Letter.dir : Letter → Source
  | .y i => (0,axis i,0)
  | .z => (0,0,axis 0)
  | .p i => (0,0,axis i.succ)

def Letter.isP : Letter → Prop
  | .p _ => True
  | _ => False

structure Factor where
  word : List (Fin 2)
  comp : Fin 2

def Factor.value (f : Factor) (r : Plane → ℝ) (x : Plane) :=
  directional (f.word.map axis) (classicalGradient r) x f.comp

structure Term where
  label : Label
  partials : List Letter
  factors : List Factor

def Term.weight (t : Term) := (t.factors.map fun f => f.word.length).sum

def Term.value (t : Term) (a : Family) (s : ℝ) (r : Plane → ℝ) (x : Plane) :=
  directional (t.partials.map Letter.dir) (a t.label) (pack s x (r x) (classicalGradient r x)) *
    (t.factors.map (fun f => f.value r x)).prod

def forcing (a : Family) (s : ℝ) (r : Plane → ℝ) (x : Plane) :=
  let w := pack s x (r x) (classicalGradient r x)
  (∑ i, ∑ j, a (some (i,j)) w * fderiv ℝ (classicalGradient r) x (axis i) j) + a none w

structure Good (n : ℕ) (t : Term) : Prop where
  partials : t.partials.length ≤ n
  factors : t.factors.length ≤ n+1
  weight : t.weight ≤ n+1
  zero : t.weight = 0 → t.label = none ∧ (∀ b ∈ t.partials, ¬b.isP)
  top : t.weight = n+1 → t.label ≠ none ∧ (∀ b ∈ t.partials, b.isP) ∧
    (∀ f ∈ t.factors, 0 < f.word.length) ∧ t.factors.length = t.partials.length+1

end Curvature.Parabolic.Continuation.ForcingFive.Expansion
