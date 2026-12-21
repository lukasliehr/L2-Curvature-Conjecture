import Curvature.Initial.ForcedStrip.VectorTrace.Basic

/-!
# Pointwise errors for the graph second derivative

Proposition 49.20 (`st:initial-angular:vector-trace-prop`).
The product of the ambient symbols and the second form comes from
the derivative of a column of the graph. The tangential derivative of
the endomorphism is estimated separately.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (form field)
open Continuity (frame length times)
open Low (symbols symbolLength)
open Norms (magnitude)
open Sobolev (sum_coord_axis axis classicalGradient)

def errorSize (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)
    (T : Ambient → AmbientTensor 0 2) (B : Ambient → AmbientTensor 1 1) (x : Ambient) :=
  (‖classicalGradient (symbols g) x‖ + symbolLength g x ^ 2 +
    symbolLength g x * magnitude g (F.thetaArray g w) x) * ‖V x‖ +
  (symbolLength g x + magnitude g (F.thetaArray g w) x) *
    (magnitude g T x + magnitude g B x) + F.tensorPLength g w B x

end Curvature.Initial.ForcedStrip.VectorTrace
