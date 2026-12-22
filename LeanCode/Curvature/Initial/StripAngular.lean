import Curvature.Initial.AngularDecay
import Curvature.Initial.AngularDecay.Selected
import Curvature.Initial.AngularDecay.Parabolic
import Curvature.Initial.StripSelection.Joint
import Curvature.Initial.NormalPacket.Basic

/-!
# Angular parabolic estimates on the selected family

Items (P1) and (Q) for `st:initial-angular:forced-strip:inputs`.
Use the family selected for the given cutoff input in each proof.
The nonuniform constants in decay enter only through finiteness
and the class of admissible parabolic test fields.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripAngular
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open ForcedStrip (Direction AngularEstimates Finiteness)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

theorem inputs (P : Preparation p) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (hp : 0 < D.d.η.toReal)
    (U : NormalPacket.Member P D) (B : Frame)
    (hsmall : P.D₀^2 * D.d.η.toReal ≤ StripParabolic.smallness P.Cp)
    {CL : ℝ} (hc : StripParabolic.constant P.Cp ≤ CL) :
    AngularEstimates CL D.g (phase U B) ∧ Finiteness D.g (phase U B) := by
  have h := StripSelection.s2 U B
  have ht (w : Sphere) := P.trial D hs hp U (B.Q w) (B.orthogonal w)
  have he (w : Sphere) :
      EqOn ((phase U B).f w) (U.member (B.Q w) (B.orthogonal w)).graph.solution.f
        (Continuity.box 2) := fun _ _ => rfl
  have hP (w : Sphere) (d : Direction w) :=
    AngularDecay.parabolic (ht w) hsmall (he w) h (AngularDecay.selected U B d) hc
  refine ⟨⟨fun w d => (hP w d).1,fun w d => (hP w d).2.1,fun w d => (hP w d).2.2⟩,
    AngularFiniteness.finiteness fun w d => ?_⟩
  exact (AngularDecay.all h (ht w).toNormalizedPrefix (he w)
    (AngularDecay.selected U B d)).2

end Curvature.Initial.StripAngular
