import Curvature.Initial.SelectedGraphs
import Curvature.Initial.SelectedBase
import Curvature.Initial.SelectedErrors
import Curvature.Initial.SelectedCaps

/-!
# A packet input on the auxiliary metric with the original selected phase
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedGeometry
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Label Plane)
open Inversion (Seed Sign)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open NormalPacket (Member)
open ForcedStrip (Datum)
open SelectedCartesian (da dN dTheta)
open ShellPointwise (errors gradLength dPa)
open Continuity (dV)
open Bounds (GraphData)
open SelectedGraphs (Constants Ready)
open PacketInput (Base Input)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {P : Preparation p}
    {φ : CutoffData.Spatial} {D : CutoffInput p} {S : Member P D} {B : Frame}

variable {W : Constants P φ} (h : Ready W D S B)
    (Q : PacketInput.Parameters) {t : ℝ}
    (hu : PhysicalSeed.Result D.h D.g (U φ (phase S B)) (t*D.d.η.toReal))
    (he : D.d.η.toReal ∈ Ioc (0:ℝ) Q.ε₀) (ht : t ≤ Q.C)
    (hb : SelectedErrors.budget W.scale ≤ Q.C)

def base : Base Q D.d.η.toReal :=
  SelectedBase.base Q h.auxiliary (fun _ hx => (h.metric.outer _ hx).1) hu he ht

local notation "d" => base h Q hu he ht
local notation "η" => D.d.η.toReal
local notation "g" => (h.auxiliary.toRegular)

theorem errors : SelectedErrors.Data d W.scale := by
  have hm := W.dominates
  have hh : Constants.Cm P ≤ W.scale :=
    (le_mul_of_one_le_left (zero_le_one.trans (AuxiliaryMetric.constant_one _)) one_le_two).trans
      hm.metric
  have ha := h.enlarge hm.angular
  refine ⟨W.scale_one,h.metric.h2.trans (h.enlarge hh),
    fun w => (h.normal w).cartesian.h2.trans (h.enlarge hm.normal),
    fun w => (h.angular w).normal.trans ha,fun w => (h.angular w).lapse.trans ha,
    fun w x => (ShellPointwise.lapse_le g w x).trans (h.point w x),
    fun w x => (ShellPointwise.da_le g w x).trans (h.point w x),
    fun w x => (ShellPointwise.normal_le g w x).trans (h.point w x),
    fun w x => (ShellPointwise.dN_le g w x).trans (h.point w x),
    fun w x => (h.ordinary w x).trans hm.hessian⟩

include hb in
def packet : Input Q η := by
  have hC := W.scale_one
  have hc : SelectedCaps.cost W.scale ≤ Q.C := by
    refine le_trans ?_ hb
    exact mul_le_mul_of_nonneg_right (by norm_num : (6:ℝ) ≤ 7) (zero_le_one.trans hC)
  have h₀ := h.enlarge W.dominates.normal
  have h₁ := h.enlarge W.dominates.trace
  have h₂ := h.enlarge W.dominates.angular
  have h₃ := h.enlarge W.dominates.metric
  have hdata := (errors h Q hu he ht).result hb
  have hcaps := SelectedCaps.estimate d hC hc h.theta_bound h.log_bound
    (fun w => (h.angular w).theta.trans h₂) (fun w => (h.normal w).four.trans h₀)
    (h.metric.geometric.trans h₃) (fun w => (h.log_trace w).trans h₁)
  exact ⟨d,hdata.1,hcaps.1,hcaps.2.1,hcaps.2.2.1,hcaps.2.2.2,hdata.2.1,hdata.2.2⟩

end Curvature.Initial.SelectedGeometry
