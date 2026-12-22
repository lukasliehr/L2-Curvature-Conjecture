import Curvature.Initial.StripInputs.Threshold
import Curvature.Initial.StripEquation
import Curvature.Initial.StripSecond
import Curvature.Initial.PacketTransfer

/-!
# Combining the angular and physical estimates on the selected graph
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripInputs
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open ForcedStrip (Types S1 S2 S3 Low Inputs Datum)
open Parabolic.Graph (Field)
open NormalPacket (Member Statement)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {CS Cq CL L J ε : ℝ} {g k : Field}

variable (P : Preparation p) (R : Types) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (hp : 0 < D.d.η.toReal) (U : Member P D) (B : Frame)

include hs hp

theorem equation : S3 D.g D.k (phase U B) := fun w =>
  StripEquation.equation (F := phase U B) (w := w)
    (P.trial D hs hp U (B.Q w) (B.orthogonal w)) (fun _ _ => rfl)

theorem second (h : StripSecond.constant P.Cp ≤ CL) (w : Sphere) :
    Low.secondSize (phase U B) D.g D.k w ≤ ENNReal.ofReal (CL * D.d.η.toReal) := by
  have hh := StripSecond.second (F := phase U B) (w := w)
    (P.trial D hs hp U (B.Q w) (B.orthogonal w)) (fun _ _ => rfl)
  exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hp.le))

theorem datum (hsz : P.D₀^2 * D.d.η.toReal ≤ StripParabolic.smallness P.Cp)
    (ha : S1 CS D.d.η.toReal D.g D.k) (hCS : CS ≤ CL) (hc : cost P R ≤ CL)
    (hl : Low CL D.d.η.toReal D.g D.k (phase U B)) :
    Datum R CL D.d.η.toReal D.g D.k (phase U B) := by
  obtain ⟨hcalc,hfin⟩ := calculus P R D hs hp U B hsz hc
  exact ⟨enlarge ha hCS,StripSelection.s2 U B,equation P D hs hp U B,hl,hcalc,hfin⟩

end Curvature.Initial.StripInputs
