import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Source
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Commutator
import Curvature.Initial.ForcedStrip.Forcing.Cancellation.OrderZero

/-!
# Cancellation in the equation for r

Lemma 49.16 (`st:initial-angular:r-forcing`), part 2.
In the differentiated product and the commutator the two terms
containing r times the lapse Laplacian have opposite signs.
All identities hold on the open interior.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {f l : Ambient → ℝ} (H : Datum τ CL ε g k F) (d : Direction w)
    (hx : x ∈ F.inside w)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "U" => F.vectorN g w W
local notation "Δ" => F.laplaceP g w
local notation "Dₙ" => F.nScalar g w
local notation "E" => F.laplaceP g w (F.a g w)
local notation "L" => (fun y => (F.a g w y)⁻¹)

local notation "O" => F.S w
local notation "S" => F.inside w
local notation "Q₀" => (fun y => ((a y)⁻¹)^2 * v y * E y)
local notation "J₀" => J F g k w d
local notation "P₀" => P F g k w d

include H hx

theorem inv_diff : DifferentiableWithinAt ℝ L O x :=
  (((H.inverse.joint_a H.ambient).restrict w).smooth.differentiableOn
    (by simp) _ hx.1).inv (H.inverse.a_pos H.ambient.data.positive w hx.1).ne'

theorem E_diff : DifferentiableWithinAt ℝ E O x :=
  laplace_differentiable H hx (((H.inverse.joint_a H.ambient).restrict w).smooth.mono
    (fun _ hy => hy.1))

theorem principal_diff : DifferentiableWithinAt ℝ Q₀ O x :=
  (((inv_diff H hx).pow 2).mul
    ((H.inverse.regular_v H.ambient d).smooth.differentiableOn (by simp) _ hx.1)).mul
      (E_diff H hx)

theorem N_principal :
    Dₙ Q₀ x = -2 * ((a x)⁻¹)^3 * q x * v x * E x +
      ((a x)⁻¹)^2 * r x * E x + ((a x)⁻¹)^2 * v x * Dₙ E x := by
  have hd := ((H.inverse.regular_v H.ambient d).smooth.differentiableOn (by simp) _ hx.1)
  have hi : DifferentiableWithinAt ℝ (fun y => ((a y)⁻¹)^2) O x := (inv_diff H hx).pow 2
  have hv : DifferentiableWithinAt ℝ (fun y => ((a y)⁻¹)^2 * v y) O x := hi.mul hd
  rw [N_mul H hx hv (E_diff H hx),N_mul H hx hi hd,N_pow H hx,Phase.r]
  norm_num
  ring

theorem P_diff : DifferentiableWithinAt ℝ P₀ O x := by
  have hv := (H.inverse.regular_v H.ambient d).smooth.mono (show S ⊆ O from fun _ hy => hy.1)
  have hr := (H.inverse.regular_r H.ambient d).smooth.differentiableOn (by simp) _ hx.1
  have hl : DifferentiableWithinAt ℝ (F.L g w v) O x :=
    hr.sub ((inv_diff H hx).mul (laplace_differentiable H hx hv))
  have hj := (J_smooth H d).differentiableOn (by simp) _ hx.1
  have he : P₀ =ᶠ[𝓝 x] fun y => F.L g w v y + Q₀ y - J₀ y := by
    filter_upwards [(F.open_inside w).mem_nhds hx] with y hy
    rw [L_v H d hy]
    ring
  exact (((hl.add (principal_diff H d hx)).sub hj).differentiableAt
    (F.strip_mem w hx)).congr_of_eventuallyEq he |>.differentiableWithinAt

theorem N_L_v :
    Dₙ r x - Dₙ (fun y => (a y)⁻¹ * Δ v y) x =
      Dₙ J₀ x + Dₙ P₀ x - Dₙ Q₀ x := by
  have hv := (H.inverse.regular_v H.ambient d).smooth.mono (show S ⊆ O from fun _ hy => hy.1)
  have hr := (H.inverse.regular_r H.ambient d).smooth.differentiableOn (by simp) _ hx.1
  have hs : DifferentiableWithinAt ℝ (fun y => (a y)⁻¹ * Δ v y) O x :=
    (inv_diff H hx).mul (laplace_differentiable H hx hv)
  have hj := (J_smooth H d).differentiableOn (by simp) _ hx.1
  have hp := P_diff H d hx
  have he : (fun y => r y - (a y)⁻¹ * Δ v y) =ᶠ[𝓝 x] (fun y => J₀ y + P₀ y - Q₀ y) := by
    filter_upwards [(F.open_inside w).mem_nhds hx] with y hy
    change F.L g w v y = _
    rw [L_v H d hy]
    ring
  have ht : DifferentiableWithinAt ℝ (fun y => J₀ y + P₀ y) O x := hj.add hp
  rw [← N_sub H hx hr hs,N_congr H he,N_sub H hx ht (principal_diff H d hx),
    N_add H hx hj hp]

omit H hx in
private theorem cancel {A Q H₀ D V T G Z R X Y J P F₀ : ℝ} (ha : A ≠ 0)
    (hN : X - Y = J + P - (-2 * A⁻¹^3 * Q * V * Z + A⁻¹^2 * R * Z + A⁻¹^2 * V * F₀))
    (hC : A^2 * (Y - A⁻¹ * D) = -(Q + A * H₀) * T + G + Z * R) :
    X - A⁻¹ * D =
      -A⁻¹^2 * (Q + A * H₀) * T + A⁻¹^2 * G +
      2 * A⁻¹^3 * Q * V * Z - A⁻¹^2 * V * F₀ + J + P := by
  have h := congrArg (A⁻¹^2 * ·) hC
  rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ ha,one_pow,one_mul] at h
  linarith only [hN,h]

/-- The first forcing differentiated along the strip normal. -/
theorem L_r :
    F.L g w r x =
      -((a x)⁻¹)^2 * (q x + a x * F.H g w x) * Δ v x +
      ((a x)⁻¹)^2 * F.divP g w (flux F g w v) x +
      2 * ((a x)⁻¹)^2 * form (g x) (p x) (F.dP g w r x) +
      2 * ((a x)⁻¹)^3 * q x * v x * E x - ((a x)⁻¹)^2 * v x * Dₙ E x +
      Dₙ J₀ x + Dₙ P₀ x := by
  have hv := (H.inverse.regular_v H.ambient d).smooth.mono (show S ⊆ O from fun _ hy => hy.1)
  have hn := N_L_v H d hx
  rw [N_principal H d hx] at hn
  have hc := normal_commutator H hx hv
  rw [add_assoc (-(q x + a x * F.H g w x) * Δ v x)] at hc
  refine (cancel (H.inverse.a_pos H.ambient.data.positive w hx.1).ne' hn hc).trans ?_
  unfold Phase.r
  ring

end Curvature.Initial.ForcedStrip.Forcing
