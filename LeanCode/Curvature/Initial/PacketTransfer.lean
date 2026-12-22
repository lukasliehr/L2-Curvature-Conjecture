import Curvature.Initial.PacketTransfer.Lapse

/-!
# The lapse bound on the selected family

Lemma `st:initial-angular:forced-strip:inputs`, (L1). The extra
terms from the normal packet are added to the seven spatial terms
with the same constant in every direction.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PacketTransfer
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup Matrix3)
open Local (rotate)
open Continuity (times box Incoming Prepared)
open Sobolev (axis)
open SelectedStrip (Preparation)
open Continuity (Na area leafSup incoming_prefix)
open NormalLapseEstimate (Nq)
open StripSelection (Frame phase)
open ForcedStrip (Phase Low)
open ForcedStrip.Norms (leafLp mixedLp timeSup mixedH leafH)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

variable (P : Preparation p) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (hp : 0 < D.d.η.toReal)
    (U : NormalPacket.Member P D) (B : Frame) {C : ℝ} (hq : NormalPacket.Statement P D U C)
    (w : Sphere)
local notation "φ" => phase U B

include hs hp hq

theorem extra :
    mixedLp φ D.g w ⊤ 4 ((φ).q D.g w) + mixedH φ w 2 (-1/2) ((φ).nScalar D.g w ((φ).q D.g w)) ≤
      ENNReal.ofReal (C * D.d.η.toReal) :=
  transfer (F := φ) (w := w) (P.trial D hs hp U (B.Q w) (B.orthogonal w))
    (fun _ _ => rfl) (hq (B.Q w) (B.orthogonal w))

theorem mem {s : ℝ} (ht : s ∈ times 2) :
    MemLp (fun y => (φ).nScalar D.g w ((φ).q D.g w) ((φ).X w (s,y))) 2
      ((φ).chartArea D.g w s) :=
  normal_mem (F := φ) (w := w) (P.trial D hs hp U (B.Q w) (B.orthogonal w))
    (fun _ _ => rfl) (hq (B.Q w) (B.orthogonal w)) ht

theorem lapse {A : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hsp : Low.spatialLapse φ D.g w ≤ ENNReal.ofReal (A * D.d.η.toReal)) :
    Low.lapseSize φ D.g w ≤ ENNReal.ofReal ((A+C) * D.d.η.toReal) := by
  rw [Low.lapseSize,add_assoc,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hsp (extra P D hs hp U B hq w)

end Curvature.Initial.PacketTransfer
