import Curvature.Initial.WordDerivatives.Profile
import Curvature.Initial.ScalarPackets.Tests

/-!
# Four plus-branch packet tests for a fixed scalar profile

Lemma `st:fd085-1:far`. The two scale thresholds and the cost
are chosen before the input and the lower separation parameter.
The complex amplitudes are the ones used for word derivatives.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FarPacket
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open PacketInput (Parameters Input Word)
open Inversion (Seed Amplitude)
open WordDerivatives (amplitude)
open SmoothProfile (Sizes)
open ScalarAssembly (Partitions P1 P2 P3 P5 Tangent band width AngleSupport BallSupport cap K₁)
open Optical.NormalData (plus)
open Differentiate (normalization)
open DiagonalCaps (Side Caps)
open Bounds (Bounded)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

structure Result {P : Parameters} {ε : ℝ} (D : Input P ε) (W : Word)
    (N : Partitions) (B : ℝ) (L : ℕ) (C : ℝ) (hb : Bounded (amplitude D W)) : Prop where
  p1 : P1 D.phase plus hb N B (C * W.V ε)
  p2 : P2 D.phase plus hb N B L (C * W.V ε * ε)
  p3 : P3 D.phase plus hb N B L (C * W.V ε * ε)
  p5 : P5 D.phase plus hb (C * W.V ε)

def Statement (P : Parameters) (W : Word) (N : Partitions) (B : ℝ) : Prop :=
  ∃ Lp : ℕ, 1 ≤ Lp ∧ ∃ δ ∈ Ioc (0:ℝ) P.ε₀, ∃ C : ℝ, 1 ≤ C ∧
    ∀ {L : ℕ}, Lp ≤ L → N.valid L → ∀ {ε : ℝ} (D : Input P ε), ε ≤ δ →
      ∀ hb : Bounded (amplitude D W), Result D W N B L C hb

end Curvature.Initial.FarPacket
