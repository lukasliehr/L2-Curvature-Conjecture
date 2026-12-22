import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Caps
import Curvature.Initial.ForcedStrip.Forcing.First
import Curvature.Initial.ForcedStrip.Forcing.Weak.Lapse

/-!
# The scalar terms in the equation for r

For `st:initial-angular:r-forcing`, substitute the equation for NE
before grouping the three divergences. The qvE product appears once
with coefficient 2 and once with coefficient −1.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open Norms (timeSup leafH leafLp stripSup stripLp mixedH mixedLp magnitude multiplier)
open Low (vectorSize)
open LapseMultipliers (reciprocal)
open FirstNormal.Bulk (Estimate)
open VectorTrace.Elliptic (form_le)
open VectorTrace (regular_dP regular_prod)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (F : Phase) (g : Field) (w : Sphere) (d : Direction w)
local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "v" => F.v w g d
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "E" => F.laplaceP g w (F.a g w)
local notation "θ" => F.thetaArray g w
local notation "L₂" => reciprocal F g w 2
local notation "L₃" => reciprocal F g w 3

namespace Principal

def strong (x : Ambient) :=
  -L₂ x * (q x + a x * F.H g w x) * F.laplaceP g w v x +
  (L₃ x * q x + L₂ x * F.H g w x) * v x * E x -
  2 * L₃ x * v x * form (g x) (p x) (F.dP g w q x)

def weak (x : Ambient) :=
  L₂ x * form (g x) (p x) (F.dP g w r x)

end Principal

def principal (x : Ambient) :=
  Principal.strong F g w d x + L₂ x * F.divP g w (flux F g w v) x -
    (L₂ x * v x) * F.divP g w (F.dP g w q) x -
    (L₃ x * v x) * F.divP g w (flux F g w a) x +
    2 * Principal.weak F g w d x

variable {F g w} {τ : Types} {CL ε : ℝ} {k : Field} {x : Ambient}

/-- The closed-strip split into the principal forcing and the two
normal derivatives. -/
theorem L_r_principal (H : Datum τ CL ε g k F) (d : Direction w) (hx : x ∈ F.S w) :
    F.L g w (F.r w g d) x = principal F g w d x +
      F.nScalar g w (J F g k w d) x + F.nScalar g w (P F g k w d) x := by
  rw [L_r_closed H d hx,N_E_closed H hx]
  unfold principal Principal.strong Principal.weak reciprocal
  ring

end Curvature.Initial.ForcedStrip.Forcing
