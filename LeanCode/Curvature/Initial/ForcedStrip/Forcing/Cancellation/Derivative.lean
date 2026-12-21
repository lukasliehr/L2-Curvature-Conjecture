import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Basic

/-!
# Scalar derivative rules for the normal forcing

For `st:initial-angular:r-forcing` take spatial derivatives before
evaluation on the normal. All formulae here use the original strip
within differential.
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

include H hx

theorem N_mul (hf : DifferentiableWithinAt ℝ f (F.S w) x)
    (hl : DifferentiableWithinAt ℝ l (F.S w) x) :
    Dₙ (fun y => f y * l y) x = Dₙ f x * l x + f x * Dₙ l x := by
  simp only [F.nScalar_eq H.ambient.data.positive,
    fderivWithin_fun_mul (F.unique w x hx.1) hf hl,add_apply,smul_apply,smul_eq_mul]
  ring

theorem N_add (hf : DifferentiableWithinAt ℝ f (F.S w) x)
    (hl : DifferentiableWithinAt ℝ l (F.S w) x) :
    Dₙ (fun y => f y + l y) x = Dₙ f x + Dₙ l x := by
  simp only [F.nScalar_eq H.ambient.data.positive,
    fderivWithin_fun_add (F.unique w x hx.1) hf hl,add_apply]

theorem N_sub (hf : DifferentiableWithinAt ℝ f (F.S w) x)
    (hl : DifferentiableWithinAt ℝ l (F.S w) x) :
    Dₙ (fun y => f y - l y) x = Dₙ f x - Dₙ l x := by
  simp only [F.nScalar_eq H.ambient.data.positive,
    fderivWithin_fun_sub (F.unique w x hx.1) hf hl,sub_apply]

theorem N_pow (n : ℕ) :
    Dₙ (fun y => ((a y)⁻¹)^n) x = -(n:ℝ) * ((a x)⁻¹)^(n+1) * q x := by
  have ha := H.inverse.a_pos H.ambient.data.positive w hx.1
  have hd := (((H.inverse.joint_a H.ambient).restrict w).smooth.differentiableOn
    (by simp) _ hx.1).hasFDerivWithinAt
  have he : fderivWithin ℝ (fun y => ((a y)⁻¹)^n) (F.S w) x =
      (-(n:ℝ) * ((a x)⁻¹)^(n+1)) • fderivWithin ℝ a (F.S w) x := by
    cases n with
    | zero => simp
    | succ n =>
      refine (((hasDerivAt_inv ha.ne').comp_hasFDerivWithinAt x hd).pow (n+1)).fderivWithin
        (F.unique w x hx.1) |>.trans ?_
      rw [smul_smul,nsmul_eq_mul,Function.comp_apply,← inv_pow,Nat.add_sub_cancel]
      rw [show n+1+1 = n+2 from rfl,pow_add]
      ring_nf
  simp only [Phase.q,F.nScalar_eq H.ambient.data.positive,he,smul_apply,smul_eq_mul]

theorem N_inv : Dₙ (fun y => (a y)⁻¹) x = -((a x)⁻¹)^2 * q x := by
  simpa using N_pow H hx 1

omit hx in
theorem N_congr (he : f =ᶠ[𝓝 x] l) : Dₙ f x = Dₙ l x := by
  rw [F.nScalar_eq H.ambient.data.positive,F.nScalar_eq H.ambient.data.positive,
    he.fderivWithin_eq_of_nhds]

end Curvature.Initial.ForcedStrip.Forcing
