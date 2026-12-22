import Curvature.Initial.SelectedGraphs.Pointwise

/-!
# The increasing normal, second form, lapse and logarithm on one graph
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedGraphs
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Label Plane)
open Inversion (Seed)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open NormalPacket (Member)
open ForcedStrip (Datum)
open SelectedCartesian (da dN dTheta)
open ShellPointwise (errors gradLength dPa)
open Continuity (dV)
open Bounds (GraphData)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {P : Preparation p}
    {φ : CutoffData.Spatial} {D : CutoffInput p} {S : Member P D} {B : Frame}

namespace Ready
variable {W : Constants P φ} (h : Ready W D S B)

local notation "η" => D.d.η.toReal
local notation "g" => (h.auxiliary.toRegular)
local notation "G" => (h.physical.toRegular)

theorem normal (w : Sphere) : SelectedNormal.Result g G w W.normal η :=
  SelectedNormal.result h.strip h.core h.metric h.outer.1 h.outer.2 W.outer_one
    W.point_one w (fun x => (ShellPointwise.normal_le g w x).trans (h.auxiliary_errors w x))

theorem theta (w : Sphere) : SelectedTheta.Result g w W.theta η := by
  have hn := h.normal w
  exact SelectedTheta.estimate g w h.positive.le (h.small.trans W.unit)
    (zero_le_one.trans W.normal_one) hn.first hn.four hn.second

theorem lapse (w : Sphere) : SelectedLapse.Result g w W.lapse η := by
  have ht := P.trial D (h.small.trans W.below) h.positive S (B.Q w) (B.orthogonal w)
  have hc := ForcedStrip.First.small W.one h.first
  exact SelectedLapse.result h.strip h.core hc w h.outer.1 h.metric ht (fun _ _ => rfl)

theorem log (w : Sphere) : SelectedLog.Result g w W.logCost η := by
  have hl := h.lapse w
  have hf : ∀ x : Space, 3/2 ≤ ‖x‖ → D.g x = 1 :=
    fun x hx => (h.metric.outer x (le_trans (by norm_num : (1:ℝ) ≤ 3/2) hx)).1
  exact SelectedLog.estimates g w h.metric.elliptic.2 hf h.buffer.phase_bounds.exterior
    ⟨h.positive.le,h.small.trans W.unit⟩ (zero_le_one.trans W.point_one)
    (zero_le_one.trans W.angular_one) (zero_le_one.trans W.lapse_one)
    (h.half w) (fun x => (ShellPointwise.da_le g w x).trans (h.auxiliary_errors w x))
    (h.angular w).lapse hl.two hl.four hl.hessian

include h in
theorem enlarge {a : ℝ} (ha : a ≤ W.scale) :
    ENNReal.ofReal (a * η) ≤ ENNReal.ofReal (W.scale * η) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha h.positive.le)

theorem theta_bound (w : Sphere) : SelectedTheta.Result g w W.scale η := by
  have ht := h.theta w
  have hl := h.enlarge W.dominates.theta
  exact ⟨ht.two.trans hl,ht.four.trans hl,ht.derivative.trans hl⟩

theorem log_bound (w : Sphere) : SelectedLog.Result g w W.scale η := by
  have ht := h.log w
  have hl := h.enlarge W.dominates.logarithm
  exact ⟨ht.gradient_two.trans hl,ht.gradient_four.trans hl,ht.hessian.trans hl,
    ht.directional.trans hl,ht.angular_two.trans hl⟩

end Ready

end Curvature.Initial.SelectedGraphs
