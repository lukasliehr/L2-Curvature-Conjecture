import Curvature.Initial.RowFields.Basic
import Curvature.Initial.RowFields.Eval
import Curvature.Initial.CapIncrements.Curve

/-!
# Single-angle factors of a separated row

A bulk term is marked by the side containing only the lapse and
a surviving symbol power. Trace terms use a leaf of the corresponding
phase on each side. In both cases the product vanishes off the ball.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowDecomposition
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)
open RowFields (weight factor low high scaled frozen increment side symbol)
open CapIncrements (evaluate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

abbrev FieldFn := Sphere → Ambient → ℂ

def bounded (f : FieldFn) : Prop := Bounds.Bounded (fun z => f z.2 z.1)

def bulk (P : Pair) (s : Side) (j : ℕ) (w : Sphere) (x : Ambient) : ℂ :=
  (P.G.a w x : ℂ) * symbol P s w x ^ j

def size (P : Pair) := StructuredSymbol.F P.ε P.D P.E
def ratio (P : Pair) := P.caps.scale / P.d
def bulkSize (P : Pair) := P.D * size P + size P ^ 2
def traceSize (P : Pair) := size P ^ 2 * (√(ratio P) + P.d)

def Bulk (P : Pair) (C : ℝ) (s t : Side) (f g : FieldFn) : Prop :=
  ∃ j : ℕ, j ≤ 1 ∧ f = bulk P s j ∧ ∀ z ∈ (side P t).cap,
    ENNReal.ofReal (P.D ^ j) * eLpNorm (g z) 2 volume ≤ ENNReal.ofReal (C * bulkSize P)

def Trace (P : Pair) (C : ℝ) (f g : FieldFn) : Prop :=
  ∀ w ∈ P.pair.left.cap, ∀ z ∈ P.pair.right.cap,
    P.G.traceSup w (f w) * P.G.traceSup z (g z) ≤ ENNReal.ofReal (C * traceSize P)

structure Term (P : Pair) (C : ℝ) (f g : FieldFn) : Prop where
  first : bounded f
  second : bounded g
  support : ∀ w z x, P.G.R₀ < ‖x‖ → f w x * g z x = 0
  mode : Bulk P C left right f g ∨ Bulk P C right left g f ∨ Trace P C f g

def coefficient (P : Pair) (Q : Rows.Value) (f g : FieldFn)
    (x : Ambient) (w z : Sphere) : ℂ :=
  (P.d : ℂ)⁻¹ ^ 2 * evaluate Q P x one_pos one_pos w z * f w x * g z x

def row (P : Pair) (R : Rows.Row) (x : Ambient) (w z : Sphere) : ℂ :=
  evaluate R.value P x one_pos one_pos w z

def Split (P : Pair) (C : ℝ) (R : Rows.Row) :=
  ∃ f g f' g' : FieldFn, Term P C f g ∧ Term P C f' g' ∧
    ∀ x w z, row P R x w z =
      coefficient P R.q f g x w z + coefficient P R.q f' g' x w z

end Curvature.Initial.RowDecomposition
