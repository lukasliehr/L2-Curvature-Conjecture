import Curvature.Initial.PrefixGeometry.Estimate
import Curvature.Initial.PrefixTilt

/-!
# Spatial geometry from the improved norms

Lemma `st:fd067-2:geometry`. The geometric constant depends on
the prefix constant and B. The pointwise lapse estimate can use
any separately supplied positive coefficient.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixGeometry
open Parabolic.Graph (Field Ambient Plane Label Φ metric weight slope)
open RicciCoordinates (Mat form grad)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (induced thetaSize Bγ gammaChange gammaConnection planeSup normalError pointError Geometry geometricSum BγSize)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open Parabolic.Graph (form_N form_N_self form_N_vertical W_pos)
open Continuity (length)

def constant (C B : ℝ) := allowance (PrefixTilt.constant C) B

theorem constant_one (C : ℝ) {B : ℝ} (hb : 1 ≤ B) : 1 ≤ constant C B :=
  allowance_one (PrefixTilt.constant_one C) hb

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

variable {B : ℝ} (hb : 1 ≤ B) (H : NormalizedPrefix C ε g k Q u b)
    (h₁ : bulkSize b H.prefix.cap (rotate Q g) u.solution.f u.solution.dt ≤ ENNReal.ofReal (B*ε))
    (h₂ : traceSize b H.prefix.cap (rotate Q g) u.solution.f u.solution.dt ≤ ENNReal.ofReal (B*ε))
local notation "g'" => rotate Q g
local notation "k'" => rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt

include hb H h₁ h₂

theorem with_lapse {CL : ℝ} (hc : 0 < CL)
    (ha : bulk b g' f' ⊤ (fun w => a g' f' dt' w - 1) ≤ ENNReal.ofReal (CL * ε)) :
    Geometry b H.prefix.cap Q g f' dt' ε CL (constant C B) :=
  from_inputs H (PrefixTilt.constant_one _) hb (PrefixTilt.estimate H) h₁ h₂ hc ha

theorem geometry : Geometry b H.prefix.cap Q g f' dt' ε B (constant C B) :=
  with_lapse hb H h₁ h₂ (zero_lt_one.trans_le hb) (le_add_self.trans h₂)

end Curvature.Initial.PrefixGeometry
