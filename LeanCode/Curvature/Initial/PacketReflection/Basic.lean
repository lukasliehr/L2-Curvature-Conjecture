import Curvature.Initial.ScalarPacket.Hypotheses
import Curvature.FIO.Coercivity.Inputs
import Curvature.Sobolev.ComplexTests

/-!
# Signed packet conclusions on the full spectral spaces

Each extension realizes the same integral on the bounded-frequency
domain. Its derivative estimate uses the actual radius product in
L² and its shell bound is stated for arbitrary upper radius.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketReflection
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (D Bounded)
open GlobalGram (Operator Agrees)
open FIO (Scalar)
open FIO.Coercivity (Radial spatial velocity AnnularBound)
open Inversion (Sign Amplitude)
open WordDerivatives (Bound)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε K : ℝ}

def speed (d : Input P ε) (σ : Sign) : Amplitude :=
  fun z => (Inversion.c d.g d.u σ z : ℂ)

structure Extension (d : Input P ε) (σ : Sign) {b : Amplitude}
    (hb : Bounded b) (A : ℝ) (T : Operator) : Prop where
  agrees : Agrees d.phase σ hb T
  unique : ∀ S : Operator, Agrees d.phase σ hb S → S = T
  norm : ‖T‖ ≤ A
  derivative : ∀ f g : Scalar, Radial f g → Bound (T f) (A * ‖g‖)
  ball : ∀ f : D, ∀ R : ℝ, 0 < R → ScalarAssembly.BallSupport f R →
    Bound (T f.val) (A * R * ‖f.val‖)

def Realizes (d : Input P ε) (σ : Sign) (b : Amplitude) (A : ℝ) :=
  ∃ hb : Bounded b, ∃ T : Operator, Extension d σ hb A T

structure Result (d : Input P ε) (K : ℝ) : Prop where
  one : ∀ σ, ∃ T : Operator, Extension d σ ScalarAssembly.Symbol.one.bounded K T ∧
    ∀ f, |‖T f‖^2 - ‖f‖^2| ≤ 1/4 * ‖f‖^2
  speed : ∀ σ, Realizes d σ (PacketReflection.speed d σ) K
  velocity : ∀ σ, Realizes d σ (FIO.Coercivity.velocity d.g d.u σ) (K*ε)
  spatial : ∀ σ j, Realizes d σ (FIO.Coercivity.spatial d.u σ j) (K*ε)

end Curvature.Initial.PacketReflection
