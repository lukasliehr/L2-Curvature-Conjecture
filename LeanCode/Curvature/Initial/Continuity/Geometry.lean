import Curvature.Initial.Continuity.Derivative
import Curvature.Initial.Continuity.Data
import Curvature.Parabolic.Graph.Identities

/-!
# Geometric fields in the graph coordinates

Definition 45.1(A3),(A4), `st:initial-cont:setting`. Ambient arguments
are Cartesian vectors. The derivative of the extended second form
includes both connection corrections after differentiating the
projected tensor. All derivatives use the supplied time interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity
open Parabolic.Graph
open RicciCoordinates (Mat form field grad)
open Sobolev (axis)

def length (G : Mat 3) (v : Ambient) := √(form G v v)

def derivative (g : Field) (V : Ambient → Ambient) (x v : Ambient) :=
  fderiv ℝ V x v + Chart.christoffel (field g) x v (V x)

def frameD (g : Field) (i : Fin 3) (x v : Ambient) :=
  derivative g (fun y => frame (g y) i) x v

def frameDD (g : Field) (i : Fin 3) (x u v : Ambient) :=
  derivative g (fun y => frameD g i y v) x u -
    frameD g i x (Chart.christoffel (field g) x u v)

def frameDeviation (G : Mat 3) : ℝ := ⨆ i : Fin 3, ⨆ j : Fin 3, |(invRoot G - 1) i j|

def frameDLength (g : Field) (x : Ambient) :=
  √(∑ i, ∑ j, length (g x) (frameD g i x (frame (g x) j))^2)

def frameDDLength (g : Field) (x : Ambient) :=
  √(∑ i, ∑ j, ∑ l, length (g x) (frameDD g i x (frame (g x) j) (frame (g x) l))^2)

variable (c : ℝ) (g : Field) (f dt : Label → ℝ)

def rho (w : Label) := √(metric g f w).det

def area (s : ℝ) : Measure Plane :=
  volume.withDensity fun y => ENNReal.ofReal (rho g f (s,y))

def gauss (w : Label) :=
  (1/2:ℝ) * Chart.scalarCurvature (fun y => form (metric g f (w.1,y))) w.2

def a (w : Label) := dt w / weight g f w

def projection (w : Label) (v : Ambient) :=
  v - form (g (Φ f w)) (normal g f w) v • normal g f w

def christ (w : Label) := connection (g (Φ f w)) (grad g (Φ f w))

def scalarGrad (F : Label → ℝ) (w : Label) :=
  euclideanOperator (g (Φ f w))⁻¹ (WithLp.toLp 2 fun i => cartesian c f dt F (axis i) w)

def gradA := scalarGrad c g f dt (a g f dt)

def Na (w : Label) := cartesian c f dt (a g f dt) (normal g f w) w

def leafGradA (w : Label) := projection g f w (gradA c g f dt w)

def covVector (V : Label → Ambient) (w : Label) (u : Ambient) :=
  cartesian c f dt V u w + christ g f w u (V w)

def thetaExt (w : Label) (u v : Ambient) :=
  form (g (Φ f w)) (covVector c g f dt (normal g f) w (projection g f w u))
    (projection g f w v)

def meanExt (w : Label) :=
  ∑ i, thetaExt c g f dt w (frame (g (Φ f w)) i) (frame (g (Φ f w)) i)

def derivativeTheta (w : Label) (u v z : Ambient) :=
  cartesian c f dt (fun r => thetaExt c g f dt r v z) u w -
    (thetaExt c g f dt w (christ g f w u v) z + thetaExt c g f dt w v (christ g f w u z))

def tangentDerivative (V : Label → Ambient) (w : Label) (u : Ambient) :=
  covVector c g f dt V w (projection g f w u)

def gradLength (w : Label) := length (g (Φ f w)) (gradA c g f dt w)

def tangentLength (w : Label) :=
  √(∑ i, length (g (Φ f w))
    (tangentDerivative c g f dt (gradA c g f dt) w (frame (g (Φ f w)) i))^2)

def thetaLength (w : Label) := norm₃ (g (Φ f w)) (derivativeTheta c g f dt w)

theorem projection_N (hg : ∀ x, (g x).PosDef) (w : Label) :
    projection g f w (normal g f w) = 0 := by
  rw [projection,normal,form_N_self (hg _),one_smul,sub_self]

theorem projection_X (hg : ∀ x, (g x).PosDef) (w : Label) (i : Fin 2) :
    projection g f w (X (slope f w) i) = X (slope f w) i := by
  rw [projection,normal,form_N_X (hg _),zero_smul,sub_zero]

end Curvature.Initial.Continuity
