import Curvature.Initial.ForcedStrip.FirstTheta.Slots.Continuity
import Curvature.Initial.ForcedStrip.FirstTheta.Slots.Estimate
import Curvature.Initial.ForcedStrip.FirstTheta.Riccati

/-!
# Full derivative of the angular variation

Lemma 49.23 (`st:initial-angular:first-T`). The projected Riccati
estimate and both normal slot identities hold on the closed strip,
so no restriction to interior times remains in the pointwise bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL * ε ≤ 1 / 2)
    (d : Direction w) {x : Ambient}

include H hsmall

theorem tangent_le_closed (hx : x ∈ F.S w) (i j : Fin 2) :
    |VectorTrace.covTwo (F.tensorN g w (F.T₁ w g d) x)
      (F.leafFrame g w x i) (F.leafFrame g w x j)| ≤ 16 * tangentCost F g w d x := by
  refine close_tangent H d ?_ hx i j
  intro z hz
  have ha : 1/2 ≤ F.a g w z := by
    linarith only [hsmall,(abs_le.mp (Volume.lapse_bound H w z hz.1)).1]
  exact tangent_le H d hz ha

theorem derivative_le (hx : x ∈ F.S w) :
    F.tensorDLength g w (F.T₁ w g d) x ≤ 64 * majorant F g w d x :=
  derivative_of_tangent H d hx (tangent_le_closed H hsmall d hx)

end Curvature.Initial.ForcedStrip.FirstTheta
