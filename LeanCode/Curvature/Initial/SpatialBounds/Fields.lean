import Curvature.Initial.Continuity.Bootstrap
import Curvature.Initial.Local.Rotation.Basic

/-!
# Geometric and coordinate lengths in the spatial bounds

Definition `st:x3-067:spatial-bounds`. Covectors use their metric
duals. The second derivative of the normal includes the connection
correction on its first derivative slot. Cartesian arrays instead use
the Euclidean square sum of all ordered entries.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SpatialBounds

open Parabolic.Graph (Field Ambient Plane Label Φ normal slope metric weight)
open Sobolev (axis)
open RicciCoordinates (Mat form grad)
open Continuity (times box frame length a scalarGrad gradA Na projection covVector
  christ thetaExt norm₂ bulk leafSup)
open Local (rotate)

variable (c : ℝ) (g : Field) (f dt : Label → ℝ)

def vSharp (w : Label) : Ambient :=
  gradA c g f dt w - Na c g f dt w • Parabolic.Graph.normal g f w

def vLength (w : Label) := length (g (Φ f w)) (vSharp c g f dt w)

def DqLength (w : Label) :=
  length (g (Φ f w)) (projection g f w (scalarGrad c g f dt (Na c g f dt) w))

def NvLength (w : Label) :=
  length (g (Φ f w)) (covVector c g f dt (vSharp c g f dt) w (Parabolic.Graph.normal g f w))

def thetaSize (w : Label) := norm₂ (g (Φ f w)) (thetaExt c g f dt w)

def firstN (w : Label) := covVector c g f dt (Parabolic.Graph.normal g f) w

def secondN (w : Label) (u v : Ambient) :=
  covVector c g f dt (fun z => firstN c g f dt z v) w u -
    firstN c g f dt w (christ g f w u v)

def firstLength (w : Label) :=
  let G := g (Φ f w)
  √(∑ i, length G (firstN c g f dt w (frame G i))^2)

def secondLength (w : Label) :=
  let G := g (Φ f w)
  √(∑ i, ∑ j, length G (secondN c g f dt w (frame G i) (frame G j))^2)

def normalError (w : Label) := length (g (Φ f w)) (Parabolic.Graph.normal g f w - axis 2)

def partialLength (x : Ambient) := √(∑ i, ‖grad g x i‖^2)

def induced (s : ℝ) (y : Plane) := metric g f (s,y)

def gammaChange (w : Label) :=
  √(∑ i, ‖grad (induced g f w.1) w.2 i‖^2)

def gammaConnection (w : Label) :=
  let Γ := Chart.christoffel (fun y => form (induced g f w.1 y)) w.2
  √(∑ i : Fin 2, ∑ j : Fin 2, ‖Γ (axis i) (axis j)‖^2)

def Bγ (w : Label) := gammaChange g f w + gammaConnection g f w

def planeSup (b : ℝ) (p : ℝ≥0∞) (u : Label → ℝ) :=
  ⨆ s ∈ times b, eLpNorm (fun y => u (s,y)) p volume

def BγSize (b : ℝ) :=
  eLpNorm (Bγ g f) 6 (volume.restrict (box b)) +
    (planeSup b 2 (Bγ g f) + planeSup b 4 (Bγ g f))

def metricSup (b : ℝ) := ⨆ w ∈ box b, ‖metric g f w - 1‖ₑ

def pointError (w : Label) :=
  let G := g (Φ f w)
  let n := Parabolic.Graph.normal g f w
  |form G n (axis 2) - 1| + (∑ i : Fin 2, |form G n (axis i.castSucc)|) +
    ‖slope f w‖ + |weight g f w - 1| + |dt w - 1| + |f w - w.1|

theorem height_le_pointError (w : Label) : |f w - w.1| ≤ pointError g f dt w :=
  le_add_of_nonneg_left (by positivity)

variable (Q : Mat 3) (g₀ : Field)

def direction (Q : Mat 3) := euclideanOperator Q (axis 2)

/-- The frame index remains in the original axes. Only the normal is
pushed forward from its components in graph coordinates. -/
def componentError (Q : Mat 3) (g₀ : Field) (f : Label → ℝ) (i : Fin 3) (w : Label) :=
  let G := g₀ (euclideanOperator Q (Φ f w))
  form G (euclideanOperator Q (Parabolic.Graph.normal (rotate Q g₀) f w)) (frame G i) - direction Q i

def componentSup (Q : Mat 3) (g₀ : Field) (f : Label → ℝ) (b : ℝ) :=
  ⨆ i : Fin 3, bulk b (rotate Q g₀) f ⊤ (componentError Q g₀ f i)

end Curvature.Initial.SpatialBounds
