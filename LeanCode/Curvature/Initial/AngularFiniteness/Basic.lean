import Curvature.Initial.AngularDecay.Basic
import Curvature.Initial.NormalizedPrefix

/-!
# Item (Q) in a single direction

The normal estimates use the unmodified fields. Only the two
horizontal norms and their path assertions use vector remainders.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.AngularFiniteness
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box dV)
open ForcedStrip (Phase Direction S2 AmbientTensor)
open ForcedStrip.Norms (leafH mixedH horizontal mixedComponents componentsH
  timeLp timeSup timeMeasure stripLp stripSup)
open Sobolev (axis)
open RicciCoordinates (Mat form)
open AngularDecay (Rapid)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

structure AtDirection (g : Field) (F : Phase) (w : Sphere) (d : Direction w) : Prop where
  lapse : F.firstLapseSize w g d < ⊤
  normal : F.firstNormalSize w g d < ⊤
  secondLapse : F.secondLapseSize w g d < ⊤
  secondNormal : F.secondNormalSize w g d < ⊤
  time : F.C1Path w (F.v w g d)
  timeW : ∀ i, F.C1Path w (Phase.coordinate (F.firstRemainder w g d) i)
  timeZ : ∀ i, F.C1Path w (Phase.coordinate (F.secondRemainder w g d) i)

theorem finiteness {g : Field} {F : Phase}
    (h : ∀ w d, AtDirection g F w d) : ForcedStrip.Finiteness g F :=
  ⟨fun w d => (h w d).lapse,fun w d => (h w d).normal,
    fun w d => (h w d).secondLapse,fun w d => (h w d).secondNormal,
    fun w d => (h w d).time,fun w d => (h w d).timeW,fun w d => (h w d).timeZ⟩

end Curvature.Initial.AngularFiniteness
