import Curvature.Initial.TrialCurvature.Basic
import Curvature.Initial.StripParabolic.Graph
import Curvature.Initial.IncomingAll
import Curvature.Initial.NormalLapseEstimate.Ambient
import Curvature.Initial.PrefixTilt.Weight

/-!
# Continuity of the trial curvature source

All terms, including the horizontal derivative of the inverse
graph metric, have their ordinary continuous representatives
through the two time faces.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box bulk gradLength tensorLength derivativeLength ricciLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open FirstOrder.Metric (metricCost metricCost_nonneg)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


theorem second_continuous {g : Field} (hg : ContDiff ℝ ∞ g) :
    Continuous (secondPartialLength g) := by
  rw [← funext (FirstOrder.Metric.gradient_norm hg)]
  exact (Sobolev.classicalGradient_continuous
    ((FirstOrder.Metric.G_smooth hg).of_le (by simp))).norm

variable {C ε b d : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
    (H : TrialPrefix C ε g k Q u b d)
local notation "G" => rotate Q g
local notation "K" => rotate Q k
local notation "F" => u.solution.f
local notation "Dt" => u.solution.dt
local notation "cp" => H.prefix.cap
local notation "θ" => thetaSize cp G F Dt
local notation "da" => gradLength cp G F Dt
local notation "dda" => D2aLength cp G F Dt
local notation "μB" => volume.restrict (box b)

include H

theorem change_continuous : ContinuousOn (IncomingCoefficients.change G F) (box b) := by
  have hc : ContDiffOn ℝ ∞ (IncomingCoefficients.A G F) (box b) :=
    (ConnectionTrace.matrixOf.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
        ((StripParabolic.graph_jets H).metric i j).smooth)).sub contDiffOn_const
  have hd := hc.fderivWithin (Continuity.box_unique H.toNormalizedPrefix.measures.span)
    (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))
  refine ContinuousOn.sqrt (continuousOn_finsetSum _ fun i _ => ContinuousOn.pow
    (ContinuousOn.norm ?_) 2)
  refine (hd.continuousOn.clm_apply
    (continuousOn_const (c := ((0:ℝ),RicciCoordinates.axis i)))).congr ?_
  intro z hz
  have he := ((hc.differentiableOn (by simp) _ hz).hasFDerivWithinAt.comp z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2).hasFDerivWithinAt
    (show MapsTo (fun y => (z.1,y)) univ (box b) from fun _ _ => ⟨hz.1,trivial⟩))
  exact DFunLike.congr_fun (he.hasFDerivAt univ_mem).fderiv (RicciCoordinates.axis i)

theorem tensor_continuous :
    ContinuousOn (tensorLength G K ∘ Φ F) (box b) :=
  (NormalLapseEstimate.tensor_continuous (Local.of_radius H.toNormalizedPrefix.rotated.local_data.toData)).comp_continuousOn H.toNormalizedPrefix.measures.smooth_graph.continuousOn

theorem hessian_continuous : ContinuousOn dda (box b) := by
  obtain ⟨_,_,_,hc,he⟩ := PrefixTilt.extension H.toNormalizedPrefix
  exact (LapseRecovery.Dv_continuous hc H.prefix he).2

theorem lower_continuous : ContinuousOn (lowerOrder cp G K F Dt) (box b) := by
  have hm := H.toNormalizedPrefix.measures
  have hi := (PrefixTilt.partial_continuous hm.metric).comp_continuousOn hm.smooth_graph.continuousOn
  exact ((((LapseRecovery.theta_continuous H.toNormalizedPrefix).add hi).add
    (tensor_continuous H)).add (LapseRecovery.grad_continuous H.toNormalizedPrefix)).add
      (change_continuous H)

theorem forcing_continuous : ContinuousOn (forcing cp G K F Dt) (box b) := by
  have hm := H.toNormalizedPrefix.measures
  have hi := (second_continuous hm.metric).comp_continuousOn hm.smooth_graph.continuousOn
  have hr : ContinuousOn (fun w => ricciLength G (Φ F w) + derivativeLength G K (Φ F w))
      (box b) := by
    refine (NormalLapseEstimate.R₀_continuous H.toNormalizedPrefix).congr ?_
    intro z _
    exact add_comm ..
  exact ((((hr.add hi).add (LapseRecovery.grad_continuous H.toNormalizedPrefix)).add
    (hessian_continuous H)).add ((lower_continuous H).pow 2))

theorem gauss_continuous : ContinuousOn (gaussSource cp G F Dt) (box b) := by
  have he := Local.of_radius H.toNormalizedPrefix.rotated.local_data.toData
  exact ((NormalLapseEstimate.ricci_continuous he).comp_continuousOn
    H.toNormalizedPrefix.measures.smooth_graph.continuousOn).add
      ((LapseRecovery.theta_continuous H.toNormalizedPrefix).pow 2)

end Curvature.Initial.TrialCurvature
