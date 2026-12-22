import Curvature.Initial.TrialPrefix

/-!
# Lapse recovery sizes

The six inputs use the actual ambient volume and the ordinary
closed-interval suprema from `st:fd067-2:trial`. The output is
the six-term sum in `st:fd067-2:lapse-recovery`.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame length a Na gradA covVector projection
  gradLength tangentLength bulk leafSup)
open SpatialBounds (thetaSize vSharp vLength DqLength DvLength D2aLength)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c ε C : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}

def R (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  leafSup b g f 2 (vLength c g f dt) + leafSup b g f 2 (Na c g f dt) +
    bulk b g f 2 (D2aLength c g f dt) + bulk b g f 2 (DqLength c g f dt) +
    bulk b g f 4 (thetaSize c g f dt) * bulk b g f 4 (gradLength c g f dt) +
    bulk b g f 4 (gradLength c g f dt)^2

def result (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  leafSup b g f 2 (gradLength c g f dt) + bulk b g f 2 (tangentLength c g f dt) +
    bulk b g f 2 (DvLength c g f dt) + leafSup b g f 4 (vLength c g f dt) +
    bulk b g f 6 (vLength c g f dt) + bulk b g f ⊤ (fun w => a g f dt w - 1)

theorem terms :
    leafSup b g f 2 (vLength c g f dt) + leafSup b g f 2 (Na c g f dt) ≤ R b c g f dt ∧
    bulk b g f 2 (D2aLength c g f dt) ≤ R b c g f dt ∧
    bulk b g f 2 (DqLength c g f dt) ≤ R b c g f dt ∧
    bulk b g f 4 (thetaSize c g f dt) * bulk b g f 4 (gradLength c g f dt) ≤ R b c g f dt ∧
    bulk b g f 4 (gradLength c g f dt)^2 ≤ R b c g f dt :=
  ⟨le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)),
    le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add)),
    le_add_self.trans (le_self_add.trans le_self_add),
    le_add_self.trans le_self_add,le_add_self⟩

end Curvature.Initial.LapseRecovery
