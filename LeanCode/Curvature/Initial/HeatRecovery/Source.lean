import Curvature.Initial.HeatRecovery.Equation
import Curvature.Initial.NormalLapseEstimate.Ambient

/-!
# Pointwise size of the heat source

For `st:fd067-2:heat-q`, differentiate k on both normal slots
and use the acceleration bound at the actual lapse. The source
is evaluated on the regular extension, but the phase relation
is used only on the closed prefix.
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
open Continuity (tensorLength)
open LocalLevels (normalPart)
local notation "D" => levels H
local notation "B" => tensor H

theorem source_formula {x : Ambient} (hx : x ∈ LapseBridge.U H) :
    (D).phaseSource B x =
      (D).normSq x + (D).combined B x (N H x) (N H x) +
        2 * B x ((D).alpha x) (N H x) := by
  rw [LocalLevels.Data.phaseSource,(D).combined_apply,
    (D).normalK_action B (LapseBridge.k_regular H) (geometry H).isOpen (Subset.refl _) hx
      (D).smooth_normal (D).smooth_normal,
    LapseBridge.k_symm H x hx (N H x) ((D).metric.toSmoothMetric.cov (N H) (N H) x)]
  unfold LocalLevels.Data.alpha normalPart
  ring

theorem norm_sq (hs : s ∈ times b) (y : Plane) :
    (D).normSq (X H s y) = thetaSize c' g' f' dt' (s,y) ^ 2 := by
  have he := NormalLapseEstimate.theta_eq H hs y
  rw [← he,(D).normSq_pair,Bochner.tensorNorm_sq]

theorem combined_bound (hs : s ∈ times b) (y : Plane) :
    |(D).combined B (X H s y) (N H (X H s y)) (N H (X H s y))| ≤ R₀ g' k' f' (s,y) := by
  have hx := mem H (before H hs) y
  have he := (D).combined_le B hx (N H (X H s y)) (N H (X H s y))
  rw [(D).unit hx,Real.sqrt_one,mul_one,mul_one] at he
  refine he.trans_eq ?_
  have hd := NormalLapseEstimate.derivative_eq (chart H) hx
  have hr := NormalLapseEstimate.ricci_eq (chart H) hx
  refine (congrArg₂ (· + ·) hd hr).trans ?_
  rw [X_eq H hs]
  rfl

theorem acceleration_bound (hs : s ∈ times b) (y : Plane) :
    |B (X H s y) ((D).alpha (X H s y)) (N H (X H s y))| ≤
      tensorLength g' k' (Φ f' (s,y)) * (2 * gradLength c' g' f' dt' (s,y)) := by
  have hx := mem H (before H hs) y
  have he := (D).metric.form_le B (X H s y) ((D).alpha (X H s y)) (N H (X H s y))
  rw [(D).unit hx,Real.sqrt_one,mul_one] at he
  refine he.trans ?_
  have hk : (D).metric.tensorNorm (Tensor.ofFormField B (X H s y)) =
      tensorLength g' k' (Φ f' (s,y)) := by
    refine (NormalLapseEstimate.tensor_eq (chart H) hx).trans ?_
    rw [X_eq H hs]
  rw [hk]
  refine mul_le_mul_of_nonneg_left ((NormalLapseEstimate.alpha_le H hs y).trans ?_)
    (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (LapseRecovery.v_le H.toNormalizedPrefix
    (show (s,y) ∈ box b from ⟨hs,trivial⟩)) (by norm_num)

theorem pointwise (hw : w ∈ box b) :
    |StripParabolic.L b g' f' dt' p' w| ≤
      thetaSize c' g' f' dt' w ^ 2 + R₀ g' k' f' w +
        4 * (tensorLength g' k' (Φ f' w) * gradLength c' g' f' dt' w) := by
  obtain ⟨s,y⟩ := w
  have hs : s ∈ times b := hw.1
  rw [equation H hs,source_formula H (mem H (before H hs) y),norm_sq H hs]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact add_le_add le_rfl (combined_bound H hs y)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (acceleration_bound H hs y)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Curvature.Initial.HeatRecovery
