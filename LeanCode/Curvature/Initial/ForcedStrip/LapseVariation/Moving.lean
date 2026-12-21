import Curvature.Initial.ForcedStrip.LapseVariation.Frozen
import Curvature.Initial.ForcedStrip.LapseVariation.Inputs

/-!
# The lapse operator applied to a moving input

Lemmas 49.13 and 49.17 (`st:initial-angular:first-variation-lemma`,
`st:initial-angular:second-lemma`). Separate the two coefficients of
the frozen operator from the variation of the function to which it is
applied. There are two copies of the mixed derivative.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)
open Continuity (frame)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace Phase

variable (F : Phase) (w : Sphere) (g : Field) (d : Direction w) (f : Ambient → ℝ)
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "b" => F.secondLapse w g d
local notation "Dₓ" => fderivWithin ℝ

def L₁ (x : Ambient) :=
  Dₓ f (F.S w) x (W x) + ((a x)⁻¹)^2 * v x * F.laplaceP g w f x -
    (a x)⁻¹ * F.C w g d 1 f x

def L₂ (x : Ambient) :=
  Dₓ f (F.S w) x (Z x) + (((a x)⁻¹)^2 * b x - 2 * ((a x)⁻¹)^3 * (v x)^2) *
    F.laplaceP g w f x + 2 * ((a x)⁻¹)^2 * v x * F.C w g d 1 f x -
    (a x)⁻¹ * F.C w g d 2 f x

end Phase
variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient} {f : Ambient → ℝ}

namespace Datum

variable (H : Datum T CL ε g k F) (d : Direction w) (hx : x ∈ F.inside w)
include H hx

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "b" => F.secondLapse w g d
local notation "Dₓ" => fderivWithin ℝ

theorem frozen_coefficients (hf : ContDiffOn ℝ ∞ f (F.inside w)) :
    F.L₁ w g d f x = iteratedDeriv 1 (fun t => F.L g (d.arc t) f x) 0 ∧
    F.L₂ w g d f x = iteratedDeriv 2 (fun t => F.L g (d.arc t) f x) 0 :=
  ⟨(H.frozen_operator_jet d hx hf).one.symm,(H.frozen_operator_jet d hx hf).two.symm⟩

theorem first_C (hf : ContDiffOn ℝ ∞ f (F.inside w)) :
    F.C w g d 1 f x =
      -2 * F.hessian g w f x (N x) (W x) - F.H₁ w g d x * F.nScalar g w f x -
        F.H g w x * Dₓ f (F.S w) x (W x) := (H.frozen_laplace_jet d hx hf).one

theorem second_C (hf : ContDiffOn ℝ ∞ f (F.inside w)) :
    F.C w g d 2 f x =
      -2 * F.hessian g w f x (W x) (W x) - 2 * F.hessian g w f x (N x) (Z x) -
        F.H₂ w g d x * F.nScalar g w f x - 2 * F.H₁ w g d x * Dₓ f (F.S w) x (W x) -
        F.H g w x * Dₓ f (F.S w) x (Z x) := (H.frozen_laplace_jet d hx hf).two

theorem moving_laplace_jet :
    Jet (fun t => F.laplaceP g (d.arc t) (F.a g (d.arc t)) x) (F.laplaceP g w a x)
      (F.C w g d 1 a x + F.laplaceP g w v x)
      (F.C w g d 2 a x + 2 * F.C w g d 1 v x + F.laplaceP g w b x) := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hv := H.inverse.regular_v H.ambient d
  have hw := H.inverse.regular_secondLapse H.ambient d
  have hi : F.inside w ⊆ F.S w := fun _ h => h.1
  have sa := ha.smooth.mono hi
  have sv := hv.smooth.mono hi
  have hn := H.normal_jet d hx
  have hh := ((H.hessian_lapse_jet d hx).apply hn).apply hn
  simp only [add_apply,smul_apply,smul_eq_mul] at hh
  rw [H.hessian_symm_inside hx sa (W x) (N x),H.hessian_symm_inside hx sa (Z x) (N x),
    H.hessian_symm_inside hx sv (W x) (N x)] at hh
  have h := ((H.laplace_lapse_jet d hx).sub hh).sub
    ((H.mean_jet d hx).mul (H.normal_lapse_jet d hx))
  have ht := h.germ (h := fun t => F.laplaceP g (d.arc t) (F.a g (d.arc t)) x)
    ((H.inverse.arc_inside d hx).mono fun _ hz =>
      H.laplaceP_eq hz.1 ((H.inverse.joint_a H.ambient).restrict _))
  rw [← H.laplaceP_eq hx.1 ha] at ht
  rw [H.first_C d hx sa,H.second_C d hx sa,H.first_C d hx sv,
    H.laplaceP_eq hx.1 hv,H.laplaceP_eq hx.1 hw]
  convert ht using 1 <;> ring

theorem moving_operator_jet :
    Jet (fun t => F.L g (d.arc t) (F.a g (d.arc t)) x) (F.L g w a x)
      (F.L₁ w g d a x + F.L g w v x)
      (F.L₂ w g d a x + 2 * F.L₁ w g d v x + F.L g w b x) := by
  have hi := (H.lapse_jet d hx).inv (H.inverse.a_pos H.ambient.data.positive w hx.1).ne'
  have ht := (H.normal_lapse_jet d hx).sub (hi.mul (H.moving_laplace_jet d hx))
  unfold Phase.L₁ Phase.L₂ Phase.L
  convert ht using 1 <;> ring

end Datum
end Curvature.Initial.ForcedStrip
