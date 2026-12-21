import Curvature.Initial.ForcedStrip.Low.Arrays

/-!
# Low bounds in each direction on the incoming strip

Items (L1)–(L5) of `st:initial-angular:setting`. Each displayed
sum has one common bound CL ε. Mixed infinity norms take essential
suprema in time. The drift, connection and second form estimates
instead test every closed time slice.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times box)
open Norms (magnitude mixedLp mixedH multiplier stripLp stripSup)

namespace Low
variable (F : Phase) (g : Field) (w : Sphere)

def vectorSize (g : Field) (V : Ambient → Ambient) (x : Ambient) :=
  Continuity.length (g x) (V x)

/-- (L1) through the intrinsic derivative of q. -/
def spatialLapse :=
  stripSup F w (fun x => F.a g w x - 1) +
  mixedLp F g w ⊤ 2 (fun x => F.a g w x - 1) +
  mixedLp F g w ⊤ 2 (vectorSize g (F.gradScalar g w (F.a g w))) +
  mixedLp F g w ⊤ 4 (vectorSize g (F.dP g w (F.a g w))) +
  stripLp F g w 2 (F.vectorPLength g w (F.gradScalar g w (F.a g w))) +
  stripLp F g w 2 (vectorSize g (F.vectorN g w (F.dP g w (F.a g w)))) +
  stripLp F g w 2 (vectorSize g (F.dP g w (F.q g w)))

def lapseSize :=
  spatialLapse F g w + mixedLp F g w ⊤ 4 (F.q g w) +
    mixedH F w 2 (-1/2) (F.nScalar g w (F.q g w))

def thetaSize :=
  mixedLp F g w ⊤ 2 (magnitude g (F.thetaArray g w)) +
  mixedLp F g w ⊤ 4 (magnitude g (F.thetaArray g w)) +
  stripLp F g w 2 (F.tensorDLength g w (F.thetaArray g w))

def normalSize :=
  stripSup F w (fun x => ‖F.N g w x - w.val‖) +
  stripLp F g w 2 (F.vectorDLength g w (F.N g w)) +
  stripLp F g w 4 (F.vectorDLength g w (F.N g w)) +
  stripLp F g w 2 (F.vectorDDLength g w (F.N g w))

def driftSize :=
  multiplier F g w (vectorSize g (F.drift g w)) (F.vectorPLength g w (F.drift g w))

end Low

structure Low (CL ε : ℝ) (g k : Field) (F : Phase) : Prop where
  lapse : ∀ w, Low.lapseSize F g w ≤ ENNReal.ofReal (CL * ε)
  theta : ∀ w, Low.thetaSize F g w ≤ ENNReal.ofReal (CL * ε)
  normal : ∀ w, Low.normalSize F g w ≤ ENNReal.ofReal (CL * ε)
  height : ∀ w z, z ∈ box 2 → ‖Parabolic.Graph.slope (F.f w) z‖ + |F.f w z - z.1| ≤ CL * ε
  drift : ∀ w, Low.driftSize F g w ≤ ENNReal.ofReal (CL * ε)
  connection : ∀ w, Low.connectionSize F g w ≤ ENNReal.ofReal (CL * ε)
  metric : ∀ w s, s ∈ times 2 → ∀ y, ‖F.gamma g w s y - 1‖ ≤ CL * ε
  metric_derivative : ∀ w s, s ∈ times 2 →
    Low.metricDerivativeSize F g w s ≤ ENNReal.ofReal (CL * ε)
  second : ∀ w, Low.secondSize F g k w ≤ ENNReal.ofReal (CL * ε)

end Curvature.Initial.ForcedStrip
