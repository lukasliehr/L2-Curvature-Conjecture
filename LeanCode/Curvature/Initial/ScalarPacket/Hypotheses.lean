import Curvature.Initial.ScalarPacket.Labels

/-!
# Remaining interfaces of the plus-branch argument

Separate the high-shell comparison, scalar isometry and signed
extension. Each intermediate result retains its dependence on the
partitions and the profile constants chosen before the input.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarPacket
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (Profile State Bounded)
open ScalarAssembly (Partitions band BallSupport extended P1 P2 P3 P5 P6 Symbol)
open GlobalGram (Operator Agrees)
open SmoothProfile (Sizes)
open Optical.NormalData (plus minus)
open WordDerivatives (amplitude)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open ScalarSigns (timesRadius)

variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

structure Plus (D : Input P ε) (K : ℝ) : Prop where
  one : 1 ≤ K
  estimate : ∀ W : Word, W = speed ∨ (∃ i : Primary, W = i.word) →
    ∀ hb : Bounded (amplitude D W), ∀ f : Bounds.D,
      extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (K*W.V ε) * ‖f.val‖ₑ ∧
      WordDerivatives.Bound (D.phase.T plus hb f) (K*W.V ε*‖(timesRadius f).val‖)
  gram : ∀ f : Bounds.D,
    |lpNorm (D.phase.M plus f) 2 volume ^ 2 - ‖f.val‖^2| ≤ 1/4*‖f.val‖^2

def HighSupply (P : Parameters) :=
  ∀ {K B : ℝ}, 1 ≤ K → 1 ≤ B → ∃ R : ℝ, 1 ≤ R ∧ High P K B R

def IsometrySupply (P : Parameters) (N : Partitions) :=
  ∀ {K A R : ℝ} {L : ℕ}, 1 ≤ K → 1 ≤ A → 1 ≤ R → N.valid L →
    ∃ δ > 0, Isometry P N L K A R δ

end Curvature.Initial.ScalarPacket
