import Curvature.Initial.SelectedGraphs.Sums

/-!
# Adding the estimates with the same witnesses in every direction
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

open PacketInput (H2real)
open DiagonalCaps (H1real)
open SelectedCartesian (firstLength secondLength)
open SelectedTheta (thetaLength nablaThetaLength)
open Sobolev (classicalGradient)
open ForcedStrip.Low (symbolLength)

namespace Ready
variable {W : Constants P φ} (h : Ready W D S B)

local notation "η" => D.d.η.toReal
local notation "g" => (h.auxiliary.toRegular)
local notation "G" => (h.physical.toRegular)

theorem point (w : Sphere) (x : Ambient) : errors g w x ≤ W.scale * η :=
  (h.auxiliary_errors w x).trans (mul_le_mul_of_nonneg_right W.dominates.point h.positive.le)

theorem combined (w : Sphere) :
    geometric h.auxiliary w ≤ ENNReal.ofReal (W.Cb*η) := by
  have ha := h.theta_bound w
  have hl := h.log_bound w
  have h₁ := add_le_add hl.hessian ((h.log_trace w).trans (h.enlarge W.dominates.trace))
  have h₂ := add_le_add (add_le_add h₁ ha.derivative) ha.two
  have h₃ := add_le_add (add_le_add h₂ hl.gradient_two) hl.gradient_four
  have h₄ := add_le_add (add_le_add h₃ ha.four) hl.angular_two
  have h₅ := add_le_add h₄ ((h.normal w).four.trans (h.enlarge W.dominates.normal))
  exact (add_le_add h₅ (h.metric.geometric.trans (h.enlarge W.dominates.metric))).trans
    (sums W.scale η).2.2.2

theorem directional (w : Sphere) :
    Directional h.auxiliary h.physical w W.Cb η := by
  obtain ⟨hb,hc,hd,_⟩ := sums W.scale η
  have hn := h.normal w
  have ht := h.enlarge W.dominates.normal
  have ha := h.angular w
  have hj := h.enlarge W.dominates.angular
  have hi := mul_le_mul_of_nonneg_right W.le_Cb h.positive.le
  refine ⟨fun x => ?_,(add_le_add (hn.cartesian.h2.trans ht)
      (hn.cartesian.four.trans ht)).trans hb,fun x => ?_,
    fun x => (h.ordinary w x).trans (W.dominates.hessian.trans W.le_Cb),?_,
    h.combined w,fun x => (h.physical_errors w x).trans
      ((mul_le_mul_of_nonneg_right W.dominates.point h.positive.le).trans hi),?_⟩
  · have hl := (ShellPointwise.lapse_le g w x).trans (h.point w x)
    have hv := (ShellPointwise.da_le g w x).trans (h.point w x)
    rw [← ofReal_norm]
    exact (add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hl)
      (ENNReal.ofReal_le_ofReal hv)) (hn.first.trans ht)) (hn.second.trans ht)).trans hd
  · have hh := h.point w x
    unfold errors at hh
    have h₀ := abs_nonneg ((g).a w x-1)
    have h₁ := norm_nonneg (da g w x)
    have h₂ := ShellPointwise.ddN_nonneg g w x
    exact le_trans (by linarith only [hh,h₀,h₁,h₂]) hi
  · exact (add_le_add (add_le_add (ha.lapse.trans hj) (ha.normal.trans hj))
      (ha.theta.trans hj)).trans hc
  · have htr := (h.angular_trace w).trans (h.enlarge
      ((le_mul_of_one_le_left (zero_le_one.trans W.trace_one) one_le_two).trans W.dominates.trace))
    exact (add_le_add (add_le_add (hn.physical.trans ht) (ha.physical.trans hj)) htr).trans hc

end Ready

end Curvature.Initial.SelectedGraphs
