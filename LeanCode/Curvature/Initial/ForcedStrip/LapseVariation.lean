import Curvature.Initial.ForcedStrip.LapseVariation.Moving
import Curvature.Initial.ForcedStrip.Levels.Equation

/-!
# First and second angular variations of the lapse equation

Lemmas 49.13 and 49.17 (`st:initial-angular:first-variation-lemma`,
`st:initial-angular:second-lemma`). Both equalities are at the same
interior point. The lapse equation holds there throughout a neighbourhood
of the angular parameter. No derivative of the Ricci tensor is taken.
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

variable (F : Phase) (w : Sphere) (g k : Field) (d : Direction w)
local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "a" => F.a g w
local notation "v" => F.v w g d
local notation "b" => F.secondLapse w g d
local notation "Dₓ" => fderivWithin ℝ

def Fv (x : Ambient) :=
  F.δsource g k w d 1 x - Dₓ a (F.S w) x (W x) - ((a x)⁻¹)^2 * v x * F.laplaceP g w a x +
    (a x)⁻¹ * F.C w g d 1 a x

def Fw (x : Ambient) :=
  F.δsource g k w d 2 x - 2 * F.L₁ w g d v x - F.L₂ w g d a x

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

theorem first_source :
    F.δsource g k w d 1 x =
      2 * Phase.pairTwo g (F.theta g w) (F.δtheta w g d 1) x + F.δnormalK g k w d 1 x +
      2 * Chart.ricci (field g) x (N x) (W x) := (H.source_jet d hx).one

theorem second_source :
    F.δsource g k w d 2 x =
      2 * Phase.pairTwo g (F.δtheta w g d 1) (F.δtheta w g d 1) x +
      2 * Phase.pairTwo g (F.theta g w) (F.δtheta w g d 2) x + F.δnormalK g k w d 2 x +
      2 * Chart.ricci (field g) x (W x) (W x) + 2 * Chart.ricci (field g) x (N x) (Z x) :=
  (H.source_jet d hx).two

private theorem lapse_variations :
    F.L₁ w g d a x + F.L g w v x = F.δsource g k w d 1 x ∧
    F.L₂ w g d a x + 2 * F.L₁ w g d v x + F.L g w b x = F.δsource g k w d 2 x := by
  rw [H.first_source d hx,H.second_source d hx]
  exact (H.moving_operator_jet d hx).eq (H.source_jet d hx)
    ((H.inverse.arc_inside d hx).mono fun _ ht => H.lapse_equation ht)

/-- Equation `repair:initial-angular:first-exact`. -/
theorem first_variation : F.L g w v x = F.Fv w g k d x := by
  have he := (H.lapse_variations d hx).1
  rw [Phase.L₁] at he
  rw [Phase.Fv,← he]
  ring

theorem first_C_lapse :
    F.C w g d 1 a x =
      -2 * Dₓ (F.q g w) (F.S w) x (W x) +
        2 * F.theta g w x (W x) (F.dP g w a x) - F.H₁ w g d x * F.q g w x -
        F.H g w x * Dₓ a (F.S w) x (W x) := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have ht := (H.normalize_normal d hx).1
  rw [Phase.N,map_smul,smul_apply,smul_eq_mul,
    H.inverse.musical H.ambient.data.positive w hx.1] at ht
  have hw := (mul_eq_zero.mp ht).resolve_left (H.inverse.a_pos H.ambient.data.positive w hx.1).ne'
  rw [H.first_C d hx (ha.smooth.mono (fun _ hy => hy.1)),H.hessian_mixed hx.1 ha hw,Phase.q]
  ring

/-- Equation `repair:initial-angular:first-expanded`. -/
theorem first_expanded :
    F.Fv w g k d x =
      -Dₓ a (F.S w) x (W x) - ((a x)⁻¹)^2 * v x * F.laplaceP g w a x -
      2 * (a x)⁻¹ * Dₓ (F.q g w) (F.S w) x (W x) +
      2 * (a x)⁻¹ * F.theta g w x (W x) (F.dP g w a x) -
      (a x)⁻¹ * F.H₁ w g d x * F.q g w x -
      (a x)⁻¹ * F.H g w x * Dₓ a (F.S w) x (W x) +
      2 * Phase.pairTwo g (F.theta g w) (F.δtheta w g d 1) x + F.δnormalK g k w d 1 x +
      2 * Chart.ricci (field g) x (N x) (W x) := by
  rw [Phase.Fv,H.first_source d hx,H.first_C_lapse d hx]
  ring

/-- Equation `repair:initial-angular:second-exact`. -/
theorem second_variation : F.L g w b x = F.Fw w g k d x := by
  rw [Phase.Fw,← (H.lapse_variations d hx).2]
  ring

omit H hx in
theorem second_operator (x : Ambient) :
    -2 * F.L₁ w g d v x - F.L₂ w g d a x =
      -2 * Dₓ v (F.S w) x (W x) - Dₓ a (F.S w) x (Z x) -
      2 * ((a x)⁻¹)^2 * v x * F.laplaceP g w v x +
      (2 * ((a x)⁻¹)^3 * (v x)^2 - ((a x)⁻¹)^2 * b x) * F.laplaceP g w a x +
      2 * (a x)⁻¹ * F.C w g d 1 v x - 2 * ((a x)⁻¹)^2 * v x * F.C w g d 1 a x +
      (a x)⁻¹ * F.C w g d 2 a x := by
  unfold Phase.L₁ Phase.L₂
  ring

/-- The normal-normal Hessian in the second variation contributes
a nonnegative multiple of Nq, with the same coefficient on the lapse
gradient correction. -/
theorem second_normal_slot :
    -2 * (a x)⁻¹ * F.hessian g w a x (N x) (Z x) =
      -2 * (a x)⁻¹ * F.hessian g w a x (N x) (F.projection g w x (Z x)) +
      2 * (a x)⁻¹ * form (g x) (W x) (W x) *
        (F.nScalar g w (F.q g w) x +
          (a x)⁻¹ * form (g x) (F.dP g w a x) (F.dP g w a x)) := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  rw [Phase.projection,form_symm (H.ambient.data.metric_symm x) (Z x) (N x),
    (H.normalize_normal d hx).2,map_sub,map_smul,smul_eq_mul,H.hessian_normal hx.1 ha,Phase.q]
  ring

end Datum
end Curvature.Initial.ForcedStrip
