import Curvature.Initial.IncomingCoefficients.Combine
import Curvature.Initial.Incoming
import Curvature.Initial.PrefixTilt

/-! # The unnormalized coefficient estimate of `st:fd067-2:incoming` -/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingCoefficients
open Parabolic.Graph (Field Ambient Plane Label Φ metric normal horizontal)
open RicciCoordinates (Mat form grad)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (induced thetaSize Bγ gammaChange gammaConnection planeSup)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

def constant (C : ℝ) := combined C (Incoming.constant C) (PrefixTilt.constant C)

theorem constant_one (C : ℝ) : 1 ≤ constant C :=
  combined_one _ (Incoming.constant_one _) (PrefixTilt.constant_one _)

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

theorem estimates (h : TrialPrefix C ε g k Q u b d) (hs : d^2 * ε ≤ 1) :
    Result b d ε (rotate Q g) u.solution.f u.solution.dt (constant C) :=
  from_inputs h hs (Incoming.constant_one _) (PrefixTilt.constant_one _)
    (Incoming.estimates h hs) (PrefixTilt.estimate h.toNormalizedPrefix)

end Curvature.Initial.IncomingCoefficients
