import Curvature.Initial.SelectedNormal.Core
import Curvature.Initial.SelectedNormal.Exterior
import Curvature.Initial.ShellOuter.Bounds

/-!
# Full-space estimates for the selected increasing normals

Combine the core estimates in the auxiliary metric with the exterior
estimates of both metrics. For `st:fd089-2:selected-graphs` this
supplies the derivative estimates in geometric volume and the
Cartesian H² and H¹ conclusions.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedNormal
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
open SelectedCartesian (firstLength secondLength second core outer FirstBounds)
open ForcedStrip (Datum Types Phase)

open CoreAgreement (Match)
open ShellOuter (Control)

structure Result {g h : Field} {u : Inversion.Seed} (r : Bounds.Regular g u)
    (R : Bounds.Regular h u) (w : Sphere) (K η : ℝ) : Prop where
  first : eLpNorm (firstLength r.cartesian (r.N w)) 2 (dV g) ≤ ENNReal.ofReal (K*η)
  second : eLpNorm (secondLength r.cartesian (r.N w)) 2 (dV g) ≤ ENNReal.ofReal (K*η)
  four : eLpNorm (firstLength r.cartesian (r.N w)) 4 (dV g) ≤ ENNReal.ofReal (K*η)
  cartesian : SelectedCartesian.Result (r.N w) w K η
  physical : H1real (classicalGradient (R.N w)) ≤ ENNReal.ofReal (K*η)

def geometricCost (CL Cm C A : ℝ) :=
  max A (CL + exteriorCost Cm (ShellOuter.cost C))

def normCost (CL Cm C A : ℝ) :=
  SelectedCartesian.cost Cm (geometricCost CL Cm C A)

def cost (CL Cm C A : ℝ) := max 1 (max (geometricCost CL Cm C A)
  (max (normCost CL Cm C A) (2 * (normCost CL Cm C A + ShellOuter.cost C))))

theorem cost_one (CL Cm C A : ℝ) : 1 ≤ cost CL Cm C A := le_max_left ..

theorem enlarge {V : Ambient → Ambient} {w : Sphere} {K η B : ℝ}
    (h : SelectedCartesian.Result V w K η) (he : 0 ≤ η) (hc : K ≤ B) :
    SelectedCartesian.Result V w B η := by
  have hh := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc he)
  exact ⟨h.h2.trans hh,h.four.trans hh,h.first.trans hh,h.second.trans hh,h.h1.trans hh⟩

variable {c : Choices} {S : Setup c} {p : Parameters S} {C Cm CL A : ℝ} {D : CutoffInput p}
    {u : Inversion.Seed} {τ : Types} {P : Phase}
local notation "ε" => D.d.η.toReal
variable {r : Bounds.Regular D.g u} {R : Bounds.Regular D.h u}

theorem result (H : Datum τ CL ε D.g D.k P) (m : Match D.g P r)
    (hm : AuxiliaryMetric.Result D Cm) (ho : Control r D.k C ε)
    (ho' : Control R D.l C ε) (hC : 1 ≤ C) (hA : 1 ≤ A) (w : Sphere)
    (hpt : ∀ x, ‖r.N w x - w.val‖ ≤ A*ε) :
    Result r R w (cost CL Cm C A) ε := by
  have he := H.ambient.positive.le
  have hl := zero_le_one.trans H.ambient.constant
  have hc := ShellOuter.cost_one hC
  have hp := zero_le_one.trans hc
  have hx : 0 ≤ exteriorCost Cm (ShellOuter.cost C) := by
    have := zero_le_one.trans hm.one
    unfold exteriorCost
    positivity
  have hg : 1 ≤ geometricCost CL Cm C A := hA.trans (le_max_left ..)
  have he₁ : ∀ q : ℝ≥0∞, q = 2 ∨ q = 4 →
      eLpNorm (firstLength r.cartesian (r.N w)) q (dV D.g) ≤
        ENNReal.ofReal (geometricCost CL Cm C A * ε) := by
    intro q hq
    have hq' : 1 ≤ q := by rcases hq with rfl|rfl <;> norm_num
    exact (split (D := D) (SelectedCartesian.first_continuous r w) hq' hl hx
      (core_first H m w hq) (exterior_first r w hm hc (ho.normal w) (fun _ x => ho.normal_point w x)
        hq)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) he))
  have he₂ : eLpNorm (secondLength r.cartesian (r.N w)) 2 (dV D.g) ≤
      ENNReal.ofReal (geometricCost CL Cm C A * ε) :=
    (split (D := D) (SelectedCartesian.second_continuous r w) (by norm_num) hl hx
      (core_second H m w) (exterior_second r w hm hc (ho.normal w) (fun _ x => ho.normal_point w x))).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) he))
  have h₂ := he₁ 2 (.inl rfl)
  have h₄ := he₁ 4 (.inr rfl)
  have hN : SelectedCartesian.Result (r.N w) w (normCost CL Cm C A) ε :=
    SelectedCartesian.normal hm H.ambient.unit hg r w (flat H ho w)
      (fun x => (hpt x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) he))
      h₂ h₄ he₂
  have hK : 0 ≤ normCost CL Cm C A :=
    zero_le_one.trans (SelectedCartesian.budgets hm.one hg).1
  have hY := SelectedCartesian.physical_of_bounds r R w hN hK hp (ho'.normal w)
  have ha : geometricCost CL Cm C A ≤ cost CL Cm C A := (le_max_left ..).trans (le_max_right ..)
  have hb : max (normCost CL Cm C A) (2 * (normCost CL Cm C A + ShellOuter.cost C)) ≤
      cost CL Cm C A := (le_max_right ..).trans (le_max_right ..)
  have ht := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha he)
  exact ⟨h₂.trans ht,he₂.trans ht,h₄.trans ht,enlarge hN he ((le_max_left ..).trans hb),
    hY.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hb) he))⟩

end Curvature.Initial.SelectedNormal
