import Curvature.Initial.OverlapSpatial.Test
import Curvature.Initial.OverlapCoefficients.Basic

/-!
# Linearized coefficients for angular differentiation on the shell

The index type records the height, the two slope coordinates, and the
two rotation parameters. The Hessian enters the equation linearly. Its
variation is written separately, without imposing an ordering convention
on second derivatives of the parameter fields.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellComposition
open Parabolic.Graph (Field Ambient Label Plane)
open Parabolic.Interior (Event Q D)
open Parabolic.Interior.Mixed (Letter Word jet clocks order)
open OverlapCoefficients (Domain chartA chartF)
open OverlapCylinder (ℓ ell_pos)
open RicciCoordinates (Mat)
open Sobolev (directional axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

abbrev Index := Option (Fin 2) ⊕ Fin 2

def dir : Index → Domain
  | .inl none => (SpatialRemainders.B,0)
  | .inl (some a) => (SpatialRemainders.P a,0)
  | .inr j => (0,axis j)

def argument (u : Plane) (r : Event → ℝ) (x : Event) : Domain :=
  ((x,r x,D r x),u)

def J : Option (Fin 2) → (Event → ℝ) → Event → ℝ
  | none,v,x => v x
  | some a,v,x => D v x a

variable (g k : Field) (i : Local.Rotation.Index) (u : Plane) (r : Event → ℝ)

def A (l : List Index) (a b : Fin 2) (x : Event) :=
  directional (l.map dir) (fun z => chartA g i z a b) (argument u r x)

def F (l : List Index) (x : Event) :=
  directional (l.map dir) (chartF g k i) (argument u r x)

def P (l : List Index) (x : Event) :=
  (∑ a, ∑ b, A g i u r l a b x * D (D r) x a b) + F g k i u r l x

def principal (x : Event) := chartA g i (argument u r x)

def drift (x : Event) : Plane :=
  WithLp.toLp 2 fun b => P g k i u r [.inl (some b)] x

def zeroth (x : Event) := P g k i u r [.inl none] x

def first (j : Fin 2) (x : Event) := P g k i u r [.inr j] x

def variationA (l : List Index) (j : Fin 2) (w : Event → ℝ) (a b : Fin 2) (x : Event) :=
  A g i u r (.inr j :: l) a b x +
    ∑ o, A g i u r (.inl o :: l) a b x * J o w x

def variationP (l : List Index) (j : Fin 2) (w : Event → ℝ) (x : Event) :=
  P g k i u r (.inr j :: l) x +
    (∑ o, P g k i u r (.inl o :: l) x * J o w x) +
    ∑ a, ∑ b, A g i u r l a b x * D (D w) x a b

def second (j l : Fin 2) (v w : Event → ℝ) (x : Event) :=
  variationP g k i u r [.inr j] l w x +
    (∑ o, variationP g k i u r [.inl o] l w x * J o v x) +
    ∑ a, ∑ b, variationA g i u r [] l w a b x * D (D v) x a b

end Curvature.Initial.ShellComposition
