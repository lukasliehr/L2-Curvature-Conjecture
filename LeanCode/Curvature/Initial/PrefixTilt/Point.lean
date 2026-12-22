import Curvature.Initial.PrefixTilt.Weight
import Curvature.Initial.PrefixTilt.Frame

/-!
# Ordinary derivatives needed for the L⁴ trace

For `st:PI-regx:forced-strip:tilt`, expand the connection
corrections in fixed Cartesian directions. In the derivative
of ∇N, the product of the metric derivative and ∇N is bounded
by the squares already present in the majorant W.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixTilt
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength)
open SpatialBounds (thetaSize firstLength secondLength normalError partialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open FirstOrder.Metric (metricCost metricCost_nonneg)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Propagation (normalDerivative)
open LocalLevels.Data.NormalDerivatives (cost cost_pos)

def pointCost := 50000 + 72 * (27 * cost (3/4))

theorem pointCost_one : 1 ≤ pointCost := by
  unfold pointCost
  linarith [cost_pos (by norm_num : (0:ℝ) < 3/4)]

private theorem algebra {a b d e p n r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hp : 0 ≤ p) (h₁ : n ≤ a + 12*b)
    (h₂ : r ≤ d + 27 * cost (3/4) * (e + a^2 + b^2)) :
    let V := a+b+d+e+a^2+b^2+p+p^2
    n ≤ pointCost * V ∧ r ≤ pointCost * V ∧
    12*n + 486*p ≤ pointCost * V ∧
    72*r + 5832*n*p ≤ pointCost * V := by
  have hc : 0 ≤ 27 * cost (3/4) := mul_nonneg (by norm_num)
    (cost_pos (by norm_num : (0:ℝ) < 3/4)).le
  have hx : n*p ≤ 7 * (a^2+b^2+p^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hp,sq_nonneg (a-p),sq_nonneg (b-p),
      sq_nonneg a,sq_nonneg b,sq_nonneg p]
  let V := a+b+d+e+a^2+b^2+p+p^2
  have hV : 0 ≤ V := by unfold V; positivity
  have hW : 27 * cost (3/4) * (e+a^2+b^2) ≤ 27 * cost (3/4) * V :=
    mul_le_mul_of_nonneg_left (by unfold V; nlinarith) hc
  have ht := mul_nonneg hc hV
  dsimp only [pointCost]
  unfold V at hW ht
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [sq_nonneg a,sq_nonneg b,sq_nonneg p]

variable (h : GraphExtension.Chart g k b c (plus f))
    (m : GraphMeasures.Data b g f dt) (P : Prefix b f dt)
    (he : EqOn (speed (plus f)) dt (box b))
local notation "N" => GraphExtension.normal c g (plus f)
local notation "L" => Propagation.normalDerivative c g (plus f)
local notation "x" => Φ f w
local notation "n" => firstLength P.cap g f dt w
local notation "r" => secondLength P.cap g f dt w
local notation "p" => partialLength g (Φ f w)
local notation "B" => pointCost * W P.cap g f dt w

include h m P

omit P in
theorem normal_norm (hw : w ∈ box b) : ‖N x‖ ≤ 2 := by
  rw [h.normal_at hw]
  refine (norm_le m x _).trans_eq ?_
  rw [Continuity.length,Parabolic.Graph.normal,Parabolic.Graph.form_N_self (m.definite _),
    Real.sqrt_one,mul_one]

theorem ordinary_normal (hw : w ∈ box b) (v : Ambient) :
    ‖fderiv ℝ N x v‖ ≤ (12*n + 486*p) * ‖v‖ := by
  have hv := christ_le m x v (N x)
  have he : fderiv ℝ N x v = L x v - Chart.christoffel (field g) x v (N x) :=
    (add_sub_cancel_right _ _).symm
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  rw [he]
  refine (norm_sub_le ..).trans ((add_le_add (Model.first_apply h m P hw v)
    (hv.trans (mul_le_mul_of_nonneg_left (normal_norm h m hw) (by positivity)))).trans_eq ?_)
  ring

theorem ordinary_first (hw : w ∈ box b) (v : Ambient) (i : Fin 3) :
    ‖fderiv ℝ L x v (axis i)‖ ≤ (72*r + 5832*n*p) * ‖v‖ := by
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  let Γ := Chart.christoffel (field g) x
  have he : fderiv ℝ L x v (axis i) =
      Model.two c g (plus f) x v (axis i) + L x (Γ v (axis i)) - Γ v (L x (axis i)) := by
    unfold Model.two Γ
    abel
  have h₀ := Model.second_apply h m P hw v (axis i)
  have h₁ := (Model.first_apply h m P hw (Γ v (axis i))).trans
    (mul_le_mul_of_nonneg_left (christ_le m x v (axis i)) (by positivity))
  have h₂ := (christ_le m x v (L x (axis i))).trans
    (mul_le_mul_of_nonneg_left (Model.first_apply h m P hw (axis i)) (by positivity))
  rw [he]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add h₀ h₁)) h₂).trans_eq ?_)
  rw [Sobolev.norm_axis]
  ring

include he

theorem points (hw : w ∈ box b) :
    n ≤ B ∧ r ≤ B ∧ 12*n + 486*p ≤ B ∧ 72*r + 5832*n*p ≤ B :=
  algebra (a := thetaSize P.cap g f dt w) (b := gradLength P.cap g f dt w)
    (d := thetaLength P.cap g f dt w) (e := tangentLength P.cap g f dt w)
    («p» := partialLength g (Φ f w))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Model.first_le h P he m hw) (Model.second_le h P he m hw)

end Curvature.Initial.PrefixTilt
