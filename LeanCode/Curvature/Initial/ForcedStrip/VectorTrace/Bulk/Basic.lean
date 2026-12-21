import Curvature.Initial.ForcedStrip.VectorTrace.Basic

/-!
# Size controlling the bulk errors of the vector estimate

In `st:initial-angular:vector-trace-prop`, D keeps the full normal
term and charges the horizontal norms of the remainder at scale ε.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)

def D (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)
    (T : Ambient → AmbientTensor 0 2) (B : Ambient → AmbientTensor 1 1)
    (c : Ambient) (ε : ℝ) :=
  K F g w V T B c ε + ENNReal.ofReal ε * M F w V c

end Curvature.Initial.ForcedStrip.VectorTrace
