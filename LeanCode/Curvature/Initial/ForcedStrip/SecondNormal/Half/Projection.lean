import Curvature.Initial.ForcedStrip.SecondNormal.Half.Inputs
import Curvature.Initial.ForcedStrip.SecondNormal.Multiplier

/-!
# Both variations of the projected gradient at order one half

Lemma 49.26 (`st:initial-angular:Z-bounds`). Pair Z with the
full lapse gradient, since Z need not be tangential. The two
terms where Z is a coefficient multiply fields of size O(ε).
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal.Half

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (times length)
open VectorTrace (covTwo sharp regular_prod)
open Norms (magnitude stripLp leafLp mixedLp mixedH stripSup timeSup timeLp timeMeasure
  mixedComponents componentsH components leafH)
open Low (vectorSize)
open Phase (coordinate)
open LapseMultipliers (reciprocal coefficientField)
open FirstNormal.Half (sizeV multV regular_smul measurable_sizeV)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)
    {s : ℝ} {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "Z" => F.Z w g d
local notation "v₁" => F.v w g d
local notation "v₂" => F.secondLapse w g d
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "r" => F.r w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "C" => ENNReal.ofReal CL
local notation "K" => ENNReal.ofReal (First.constant CL)
local notation "R" => ENNReal.ofReal (LapseMultipliers.constant CL)
local notation "δ" => ENNReal.ofReal ε
local notation "A" => F.A₂ w g d
local notation "L" => (1 + F.Z₂ w g d)
local notation "b" => (F.A₂ w g d + ENNReal.ofReal ε * (1 + F.Z₂ w g d))
local notation "J" => ENNReal.ofReal (multiplierCost CL)

def firstCost (c k : ℝ≥0∞) := c*k + c*(2*k)*(4*c^2) + c*2*(c*(2*k)*(29*c^2*2))

def gradCost (c : ℝ≥0∞) := 29*c^2*2 + c*2*(4*c^2)

def secondCost (c k j : ℝ≥0∞) :=
  c + 2*(c*(2*k)*k) + 2*(c*2*(c*(2*k)*(c*k))) +
    c*j*(4*c^2) + c*2*(c*j*gradCost c) + 2*(c*(2*k)*(c*(2*k)*(29*c^2*2)))

include H

theorem W_v (hx : x ∈ F.S w) :
    fderivWithin ℝ v₁ (F.S w) x (W x) = form (g x) (W x) (F.dP g w v₁ x) := by
  rw [RicciCoordinates.form_symm (H.ambient.data.metric_symm x),
    Phase.dP,F.projection_adjoint H.ambient.data.positive,
    F.projection_fixed w H.ambient.data.positive H.inverse hx _ (FirstNormal.W_tangent H d hx),
    F.scalar_musical H.ambient.data.positive]

theorem Z_a (x : Ambient) :
    fderivWithin ℝ a (F.S w) x (Z x) = form (g x) (Z x) (F.gradScalar g w a x) := by
  rw [RicciCoordinates.form_symm (H.ambient.data.metric_symm x),
    F.scalar_musical H.ambient.data.positive]

include hε

theorem Z_coeff : Coefficient F g w Z (J * L) :=
  ⟨H.inverse.regular_Z H.ambient d,ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,(H.closure_finite d).2.2.2.2.2⟩),
    multiplier_bound H (First.small H.ambient.constant hε) d⟩

theorem theta_Z : Vec F w (fun x => F.shape g w x (Z x)) ((C*J*(9*C^2)*2)*(δ*L)) := by
  have ht := (H.inverse.joint_thetaArray H.ambient).restrict w
  have he := (Z_coeff H hε d).sharp_bound H ht
    (show 9*C^2*δ < ⊤ by finiteness)
    (fun s hs => FirstNormal.Half.theta_trace H (First.small H.ambient.constant hε) hs w)
  rw [show (fun x => F.shape g w x (Z x)) =
    (fun x => sharp (g x) (θ x) (Z x)) from funext fun x => FirstNormal.shape_eq H x _]
  exact he.adjust (by ring)

theorem grad_a (w : Sphere) :
    Vec F w (F.gradScalar g w (F.a g w)) (gradCost C * δ) := by
  have hn := (N_coeff H hε w).smul H (q_bound H hε w)
  have he := (p_bound H hε w).add hn
  refine (he.congr ((H.inverse.joint_grad_a H.ambient).restrict w) ?_).adjust ?_
  · intro y _
    change F.dP g w (F.a g w) y + F.q g w y • F.N g w y = _
    rw [H.dP_eq w,Phase.q,sub_add_cancel]
  · unfold gradCost
    ring

theorem delta_first : Vec F w (F.δp w g d 1) (firstCost C K * δ) := by
  have hw := W_coeff H hε d
  have hq := hw.smul H (q_bound H hε w)
  have hh := (N_coeff H hε w).smul H (hw.inner H (p_bound H hε w))
  have he := ((v_gradient H hε d).sub hq).sub hh
  refine (he.congr (regular_delta_p H d 1) ?_).adjust ?_
  · intro y hy
    rw [(projected_gradient_variations H d hy).1,FirstNormal.W_lapse H d hy]
    rfl
  · unfold firstCost
    ring

omit H hε in
private theorem delta_cost (c k j e t l : ℝ≥0∞) (hl : 1 ≤ l) :
    let S := t + e*l
    c*t + (c*(2*k)*(k*e) + c*(2*k)*(k*e)) +
      (c*2*(c*(2*k)*(c*k*e)) + c*2*(c*(2*k)*(c*k*e))) +
      c*(j*l)*(4*c^2*e) + c*2*(c*(j*l)*(gradCost c*e)) +
      (c*(2*k)*(c*(2*k)*(29*c^2*2*e)) + c*(2*k)*(c*(2*k)*(29*c^2*2*e))) ≤
      secondCost c k j * S := by
  intro S
  have ht : t ≤ S := le_self_add
  have hu : e*l ≤ S := le_add_self
  have he : e ≤ S := (le_mul_of_one_le_right zero_le hl).trans hu
  calc
    _ = c*t + 2*(c*(2*k)*k)*e + 2*(c*2*(c*(2*k)*(c*k)))*e +
        c*j*(4*c^2)*(e*l) + c*2*(c*j*gradCost c)*(e*l) +
        2*(c*(2*k)*(c*(2*k)*(29*c^2*2)))*e := by ring
    _ ≤ _ := by
      unfold secondCost
      simp only [add_mul]
      gcongr

theorem delta_second : Vec F w (F.δp w g d 2) (secondCost C K J * b) := by
  have hw := W_coeff H hε d
  have hn := N_coeff H hε w
  have hz := Z_coeff H hε d
  have hr := hw.smul H (r_bound H hε d)
  have hv := hn.smul H (hw.inner H (v_gradient H hε d))
  have hq := hz.smul H (q_bound H hε w)
  have ha := hn.smul H (hz.inner H (grad_a H hε w))
  have hh := hw.smul H (hw.inner H (p_bound H hε w))
  have he := (((((second_gradient H d).sub (hr.add hr)).sub (hv.add hv)).sub hq).sub
    ha).sub (hh.add hh)
  refine (he.congr (regular_delta_p H d 2) ?_).enlarge ?_ (delta_cost C K J δ A L le_self_add)
  · intro y hy
    rw [(projected_gradient_variations H d hy).2,FirstNormal.W_lapse H d hy,
      W_v H d hy,Z_a H d y]
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply',two_mul,add_smul]
  · exact ENNReal.mul_lt_top (by unfold secondCost gradCost; finiteness) (budget_finite H d)

end Curvature.Initial.ForcedStrip.SecondNormal.Half
