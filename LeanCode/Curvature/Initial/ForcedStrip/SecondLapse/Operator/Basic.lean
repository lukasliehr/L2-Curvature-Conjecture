import Curvature.Initial.ForcedStrip.SecondLapse.Source.Hessian
import Curvature.Initial.ForcedStrip.SecondLapse.Factors.Basic
import Curvature.Initial.ForcedStrip.SecondLapse.Weak.Embedding

/-!
# Closed-strip representatives of the second operator forcing

For `st:initial-angular:second-A` use the coefficient variations
of the intrinsic Laplacian on the open interior. Their explicit
representatives use the prescribed spatial derivatives on both caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondLapse
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open Norms (timeSup leafH leafLp stripSup stripLp mixedH mixedLp magnitude)
open Low (vectorSize)
open LapseMultipliers (reciprocal)
open Forcing (MixedEstimate)
open VectorTrace.Elliptic (form_le)
open VectorTrace (regular_dP regular_prod)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section
variable (F : Phase) (g : Field) (w : Sphere) (d : Direction w)
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "v" => F.v w g d
local notation "b" => F.secondLapse w g d
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "E" => F.laplaceP g w (F.a g w)
local notation "θ" => F.thetaArray g w
local notation "H₁" => F.H₁ w g d
local notation "H₂" => F.H₂ w g d
local notation "Dₙ" => F.nScalar g w
local notation "Dₓ" => fderivWithin ℝ
local notation "S" => F.S w
local notation "Δ" => F.laplaceP g w

namespace Operator

def firstLower (f : Ambient → ℝ) (x : Ambient) :=
  2 * F.theta g w x (W x) (F.dP g w f x) -
    H₁ x * Dₙ f x - F.H g w x * Dₓ f S x (W x)

def firstC (f : Ambient → ℝ) (x : Ambient) :=
  -2 * Dₓ (Dₙ f) S x (W x) + firstLower F g w d f x

def secondC (x : Ambient) :=
  -2 * F.hessian g w a x (W x) (W x) - 2 * F.hessian g w a x (N x) (Z x) -
    H₂ x * q x - 2 * H₁ x * Dₓ a S x (W x) - F.H g w x * Dₓ a S x (Z x)

end Operator

open Operator

def operator (x : Ambient) :=
  -(2 * Dₓ v S x (W x)) - Dₓ a S x (Z x) -
    2 * (((a x)⁻¹)^2 * (v x * Δ v x)) - ((a x)⁻¹)^2 * (b x * E x) +
    2 * (((a x)⁻¹)^3 * (v x * (v x * E x))) +
    2 * ((a x)⁻¹ * firstC F g w d v x) -
    2 * (((a x)⁻¹)^2 * (v x * firstC F g w d a x)) +
    (a x)⁻¹ * secondC F g w d x

end

variable {τ : Types} {CL ε C₁ M : ℝ} {F : Phase} {g k : Field} {w : Sphere}
  {x : Ambient} {f : Ambient → ℝ} {V : Ambient → Ambient} {d : Direction w}
  (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
  (hfirst : First.Output F g w d ε C₁) (hM : Size F g w d M)

include H

theorem firstC_eq (d : Direction w) (hf : Regular (F.S w) f) (hx : x ∈ F.inside w) :
    Operator.firstC F g w d f x = F.C w g d 1 f x := by
  rw [H.first_C d hx (hf.smooth.mono (fun _ hy => hy.1)),
    H.hessian_mixed hx.1 hf (FirstNormal.W_tangent H d hx.1)]
  unfold Operator.firstC Operator.firstLower
  ring

theorem secondC_eq (d : Direction w) (hx : x ∈ F.inside w) :
    Operator.secondC F g w d x = F.C w g d 2 (F.a g w) x :=
  (H.second_C d hx (((H.inverse.joint_a H.ambient).restrict w).smooth.mono
    (fun _ hy => hy.1))).symm

theorem operator_eq (d : Direction w) (hx : x ∈ F.inside w) :
    operator F g w d x =
      -2 * F.L₁ w g d (F.v w g d) x - F.L₂ w g d (F.a g w) x := by
  rw [operator,firstC_eq H d (H.inverse.regular_v H.ambient d) hx,
    firstC_eq H d ((H.inverse.joint_a H.ambient).restrict w) hx,secondC_eq H d hx]
  unfold Phase.L₁ Phase.L₂
  ring

end Curvature.Initial.ForcedStrip.SecondLapse
