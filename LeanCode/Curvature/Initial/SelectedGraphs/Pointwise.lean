import Curvature.Initial.SelectedGraphs.Setup

/-!
# Pointwise and leaf bounds on both global graphs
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

theorem auxiliary_errors (w : Sphere) (x : Ambient) :
    errors g w x ≤ W.point * η :=
  ShellPointwise.pointwise h.strip h.second h.core h.outer.1 w x

theorem physical_errors (w : Sphere) (x : Ambient) :
    errors G w x ≤ W.point * η :=
  ShellPointwise.pointwise h.strip h.second h.core_physical h.outer.2 w x

theorem half (w : Sphere) (x : Ambient) : 1/2 ≤ (g).a w x :=
  (ShellPointwise.lapse_bounds h.strip h.second h.core h.outer.1
    (W.half h.positive.le h.small) w x).1

theorem ordinary (w : Sphere) (x : Ambient) :
    ShellPointwise.hessian g w x ≤ 4 * (W.point + 1) :=
  ShellPointwise.hessian_bound h.strip h.second h.core h.outer.1 w x

theorem log_trace (w : Sphere) :
    h.auxiliary.M w 2 (gradLength g (h.auxiliary.phase w).logA) ≤
      ENNReal.ofReal (2 * W.trace * η) :=
  ShellPointwise.logarithm h.strip h.second h.auxiliary h.core h.axes h.outer.1 w (h.half w)

theorem angular_trace (w : Sphere) :
    h.physical.M w 2 (dPa G w) ≤ ENNReal.ofReal (W.trace * η) :=
  ShellPointwise.angular h.strip h.second h.physical h.core_physical h.axes_physical h.outer.2 w

theorem angular (w : Sphere) : SelectedCartesian.AngularBounds (D := D) g G w W.angular := by
  obtain ⟨hl,hn,ht⟩ := h.core.bounds h.strip h.first w
  have he : ∀ x : Ambient, 1 ≤ ‖x‖ → D.g x = 1 := fun _ hx => (h.metric.outer _ hx).1
  exact SelectedCartesian.angular g G w (zero_le_one.trans (CoreAgreement.constant_one W.CL))
    (zero_le_one.trans (ShellOuter.cost_one W.outer_one)) hl hn ht
    (h.outer.1.lapse w he) (h.outer.1.error w he) (h.outer.1.theta w) (h.outer.2.theta w)

end Ready

end Curvature.Initial.SelectedGraphs
