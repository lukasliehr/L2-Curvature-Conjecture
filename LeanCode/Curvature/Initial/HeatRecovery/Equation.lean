import Curvature.Initial.HeatRecovery.Regularity
import Curvature.Initial.NormalLapseEstimate.Pullback
import Curvature.Initial.LapseBridge.Action

/-!
# Lapse equation on the closed graph

For `st:fd067-2:heat-q`, compare the extended metric and scalar
on the entire horizontal chart at fixed time. Subtracting the
constant one does not change the Hessian. The phase relation is
differentiated by uniqueness on the actual closed region.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H
open LapseBridge (ambient tensor levels chart phase X N X_eq mem before geometry smoothData)
open Continuity (a Na bulk leafSup gradLength)
open SpatialBounds (thetaSize vSharp vLength DqLength DvLength D2aLength)
open NormalLapseEstimate (speed_eq R₀)
local notation "aM" => LocalLevels.lapse (ambient H) (phase H)
local notation "p'" => deviation g' f' dt'

theorem lapse_value (hs : s ∈ times b) (y : Plane) :
    aM (X H s y) = a g' f' dt' (s,y) := by
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  rw [X_eq H hs,PrefixTilt.Model.lapse_eq (chart H) ((chart H).maps_original hw)]
  exact (chart H).lapse_at (speed_eq H) hw

theorem metric_value (hs : s ∈ times b) :
    γ g' (LapseBridge.f H) s = γ g' f' s := by
  funext y
  simp only [γ,field,LapseBridge.f,Graph.metric,GraphExtension.Phi_at hs.1,
    GraphExtension.slope_at hs.1]

theorem hessian_value (hs : s ∈ times b) :
    Chart.scalarHessian (γ g' (LapseBridge.f H) s) (fun y => aM (X H s y)) =
      Chart.scalarHessian (γ g' f' s) (fun y => p' (s,y)) := by
  rw [metric_value H hs,show (fun y => aM (X H s y)) =
      (fun y => a g' f' dt' (s,y)) from funext (lapse_value H hs)]
  unfold Chart.scalarHessian deviation
  rw [show fderiv ℝ (fun y => a g' f' dt' (s,y) - 1) =
    fderiv ℝ (fun y => a g' f' dt' (s,y)) from funext fun _ => fderiv_sub_const _]

theorem lapse_laplace (hs : s ∈ times b) (y : Plane) :
    (levels H).leafLaplace s aM (LapseBridge.leaf H (before H hs) y) =
      StripParabolic.leaf g' f' p' (s,y) := by
  refine (leaf_laplace (chart H).rising (smoothData H) (before H hs)
    (levels H).smooth_lapse y).trans ?_
  change Chart.metricTrace (γ g' (LapseBridge.f H) s)
      (Chart.scalarHessian (γ g' (LapseBridge.f H) s) (fun z => aM (X H s z))) y = _
  rw [hessian_value H hs,metric_value H hs]
  rfl

theorem phase_relation {x : Ambient} (hx : x ∈ Continuity.region b f') :
    (levels H).mean x - LocalLevels.normalPart (ambient H) (tensor H) (phase H) x = 1 - aM x := by
  have hx' : x ∈ LapseBridge.U H := by
    obtain ⟨w,hw,rfl⟩ := hx
    exact (chart H).maps_original hw
  have he : (levels H).mean x = GraphExtension.mean (LapseBridge.c H) g' (LapseBridge.f H) x := by
    rw [PrefixLevels.frame_mean _ _ (H.measures.definite _),GraphExtension.mean]
    exact Finset.sum_congr rfl fun i _ =>
      (PrefixTilt.Model.theta_eq (chart H) hx' _ _).trans (Propagation.shape_eq (chart H) x _ _)
  rw [he,LocalLevels.normalPart,PrefixTilt.Model.normal_eq (chart H) hx',
    PrefixTilt.Model.lapse_eq (chart H) hx']
  exact (geometry H).equation x hx

theorem equation (hs : s ∈ times b) (y : Plane) :
    StripParabolic.L b g' f' dt' p' (s,y) = (levels H).phaseSource (tensor H) (X H s y) := by
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  have hU : Continuity.region b f' ⊆ LapseBridge.U H := by
    rintro _ ⟨w,hw,rfl⟩
    exact (chart H).maps_original hw
  let z := LapseBridge.leaf H (before H hs) y
  have hz : z.val ∈ Continuity.region b f' := by
    change X H s y ∈ _
    rw [X_eq H hs]
    exact mem_image_of_mem _ hw
  have hh := (PrefixLevels.phase_at H.prefix (levels H) H.measures.span hU
    (LapseBridge.k_regular H) (fun _ hx => phase_relation H hx) s z hz).2
  refine Eq.trans ?_ hh
  have hq : LocalLevels.normalAction (ambient H) (phase H) aM (X H s y) =
      Na c' g' f' dt' (s,y) :=
    (LapseBridge.q_eq H _ (mem H (before H hs) y)).trans (LapseBridge.p_eq H hs y)
  change StripParabolic.L _ _ _ _ _ _ = LocalLevels.normalAction (ambient H) (phase H)
    aM (X H s y) - (aM (X H s y))⁻¹ * (levels H).leafLaplace s aM z
  rw [StripParabolic.L,normal (chart H) H.prefix hw,hq,lapse_value H hs,lapse_laplace H hs]

end Curvature.Initial.HeatRecovery
