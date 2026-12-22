import Curvature.Initial.HeatRecovery.Equation

/-!
# Plane coordinates of the projected unit frame

For `st:fd067-2:heat-q`, lower ellipticity of the induced metric
controls the horizontal coordinates of any projected unit vector.
The first derivative of the pulled-back lapse is its tangential
differential on the graph tangent frame.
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
open Continuity (frame projection projected)
open StripParabolic (space)
open PrefixTilt.Model (ortho fr fr_apply)
local notation "x" => Φ f' w
local notation "D" => levels H

theorem projection_eq (hw : w ∈ box b) (v : Ambient) :
    LocalLevels.proj (ambient H) (phase H) x v = projection g' f' w v :=
  (PrefixTilt.Model.projection_eq (chart H) ((chart H).maps_original hw) v).trans
    ((chart H).projection_at hw v)

theorem frame_projected (hw : w ∈ box b) (i : Fin 3) :
    ‖projected g' f' w (frame (g' x) i)‖ ≤ 2 := by
  let e := frame (g' x) i
  have he : form (g' x) e e = 1 := by
    change form (g' x) (frame (g' x) i) (frame (g' x) i) = _
    rw [frame,Continuity.frame_pairing (H.measures.definite _),real_inner_self_eq_norm_sq,
      Sobolev.norm_axis,one_pow]
  have hv : Graph.lift (Graph.slope f' w) (projected g' f' w e) = projection g' f' w e := by
    rw [← Graph.lift_sum,Continuity.expand_projection H.measures.definite]
  have hp := LocalLevels.Data.NormalDerivatives.proj_sq D ((chart H).maps_original hw) e
  rw [projection_eq H hw] at hp
  have hh := (H.measures.metric_bounds w hw (projected g' f' w e)).1
  rw [Graph.metric,Graph.gamma_form,hv] at hh
  have hu : form (g' x) (projection g' f' w e) (projection g' f' w e) ≤ 1 :=
    hp.trans_le ((sub_le_self _ (sq_nonneg _)).trans_eq he)
  change ‖projected g' f' w e‖ ≤ _
  nlinarith only [hh,hu]

theorem v_pair (hw : w ∈ box b) (v : Ambient) :
    form (g' x) (vSharp c' g' f' dt' w) v =
      form (g' x) (vSharp c' g' f' dt' w) (projection g' f' w v) := by
  have hv := LapseRecovery.Model.v_eq (chart H) H.prefix (speed_eq H) hw
  rw [← hv,← projection_eq H hw]
  change ambient H x (LocalLevels.dP (ambient H) (phase H) aM x) v =
    ambient H x (LocalLevels.dP (ambient H) (phase H) aM x)
      (LocalLevels.proj (ambient H) (phase H) x v)
  rw [(D).dP_pair ((chart H).maps_original hw),(D).dP_pair ((chart H).maps_original hw),
    (D).proj_idem ((chart H).maps_original hw)]

theorem first_jet (hs : s ∈ times b) (y : Plane) (i : Fin 2) :
    space i p' (s,y) =
      form (g' (Φ f' (s,y))) (vSharp c' g' f' dt' (s,y)) (Parabolic.Graph.X (Graph.slope f' (s,y)) i) := by
  rw [← Graph.lift_axis]
  exact LapseRecovery.slice_derivative (chart H) H.prefix (speed_eq H) H.measures hs y (axis i)

theorem frame_pair (hw : w ∈ box b) (i : Fin 3) :
    |form (g' x) (vSharp c' g' f' dt' w) (frame (g' x) i)| ≤
      2 * (|space 0 p' w| + |space 1 p' w|) := by
  have he (j : Fin 2) : |projected g' f' w (frame (g' x) i) j| ≤ 2 :=
    (PiLp.norm_apply_le _ _).trans (frame_projected H hw i)
  rw [v_pair H hw,← Continuity.expand_projection H.measures.definite,Fin.sum_univ_two,map_add,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_add]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,← first_jet H hw.1 w.2 0,← first_jet H hw.1 w.2 1]
  exact add_le_add (mul_le_mul_of_nonneg_right (he 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (he 1) (abs_nonneg _))

theorem v_pointwise (hw : w ∈ box b) :
    vLength c' g' f' dt' w ≤ 6 * (|space 0 p' w| + |space 1 p' w|) := by
  let r := |space 0 p' w| + |space 1 p' w|
  change Continuity.length (g' x) (vSharp c' g' f' dt' w) ≤ 6*r
  have hr : 0 ≤ r := add_nonneg (abs_nonneg _) (abs_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PrefixTilt.Model.parseval (chart H)]
  refine (PrefixTilt.sum3_le (a := (2*r)^2) fun i => ?_).trans (by nlinarith [sq_nonneg r])
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (frame_pair H hw i) 2

end Curvature.Initial.HeatRecovery
