import Curvature.Initial.Rows.Fields
import Curvature.Initial.CapTests.Pointwise
import Curvature.Initial.Bounds.Geometry

/-!
# Single-angle fields for the Cartesian rows

Keep the two symbol scales separate. On the right the symbol is
conjugated before taking its spatial derivatives. Both differences of
the second form use the left center and the same cap separation.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowFields
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

theorem regular : Bounds.Regular P.G.g P.G.u :=
  ⟨⟨P.metric_smooth,P.G.positive⟩,P.phase_smooth,fun x w => P.G.regular w x⟩

def side : Side → DiagonalCaps.Side P.caps
  | left => P.pair.left
  | right => P.pair.right

def weight : Kind → ℝ
  | geo => P.ε
  | sym => P.E

theorem weight_nonneg (k : Kind) : 0 ≤ weight P k := by
  cases k
  · exact P.ε_pos.le
  exact P.nonneg

def symbol : Side → Sphere → Ambient → ℂ
  | left,w,x => P.b.value (x,w)
  | right,w,x => star (P.c.value (x,w))

def scalar (s : Side) : Kind → Sphere → Ambient → ℂ
  | geo,w,x => (P.G.logA w x : ℂ)
  | sym,w,x => symbol P s w x

def form (s : Side) (b : Bool) (w : Sphere) (x : Ambient) : Chart.Form Ambient :=
  if b then
    match s with
    | left => -(P.d⁻¹ • (P.G.theta w x - P.G.theta P.pair.left.center x))
    | right => P.d⁻¹ • (P.G.theta w x - P.G.theta P.pair.left.center x)
  else P.G.theta w x

def low (s : Side) : Low → Sphere → Ambient → ℂ
  | .form b i j,w,x => form P s b w x (axis i) (axis j)
  | .alpha i,w,x => P.G.alpha w x i
  | .tangent i,w,x => fderiv ℝ (symbol P s w) x ((P.G.phase w).project x (axis i))
  | .normal k,w,x => fderiv ℝ (scalar P s k w) x (P.G.N w x)

def high (s : Side) : High → Sphere → Ambient → ℂ
  | .form b i j k,w,x =>
      Chart.formD P.G.metric.dot (form P s b w) x (axis i) (axis j) (axis k)
  | .hessian a i j,w,x =>
      P.G.metric.complexHessian (scalar P s a w) x (axis i) ((P.G.phase w).project x (axis j))

def isNormal : Low → Bool
  | .normal _ => true
  | _ => false

def frozen (a : Low) : Ambient → ℂ :=
  if isNormal a then 0 else low P left a P.pair.left.center

def factor (a : Low) : ℝ := if isNormal a then P.d else 1

structure FirstBound (w : Sphere) (f : Ambient → ℂ) (A : ℝ) : Prop where
  fourth : eLpNorm f 4 volume ≤ ENNReal.ofReal A
  trace : P.G.traceSup w f ≤ ENNReal.ofReal A

structure Regular (f : Sphere → Ambient → ℂ) : Prop where
  continuous : Continuous (Function.uncurry f)
  zero : ∀ w x, P.G.R₀ < ‖x‖ → f w x = 0

end Curvature.Initial.RowFields
