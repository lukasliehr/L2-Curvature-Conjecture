import Curvature.Registration.Family.Phases.Chart
import Curvature.SpatialCap.Setting.Face

/-!
# The original normalized generator in normal coordinates

All identities hold on the entire product. In particular the
normal covector uses the within-slab differential, so only values
of the phase on the original temporal side enter at a cap.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitPhase

open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
open SpatialCap (slab slab_unique)
open Bel (ChartSmooth)
local notation "A" => 𝓡∂ 4
local notation "D" => 𝓘(ℝ,Model)

variable {R : UnitSlab true} (P : UnitPhase R) (θ : Sphere) {z : Model}

def coordL (z : Model) : Model :=
  (R.frame z.1 z.2).inverse (P.L θ (R.Y z))

theorem push_coordL (hz : z ∈ slab) :
    R.frame z.1 z.2 (P.coordL θ z) = P.L θ (R.Y z) :=
  (R.coord_invertible hz).self_apply_inverse _

theorem smooth_L : SmoothField A (P.L θ) := by
  have he : P.L θ = P.b θ • gradient A R.g (P.u θ) := by
    funext p
    rw [Pi.smul_apply',P.gradient_eq,smul_inv_smul₀ (P.positive θ p).ne']
  rw [he]
  exact Coarea.smooth_smul_field (P.setting θ).smooth_b
    (Coarea.smooth_gradient R.slab.metric.toSmoothMetric (P.setting θ).smooth_u)

theorem coordL_smooth : ChartSmooth slab (P.coordL θ) :=
  R.pullback_smooth (P.smooth_L θ)

theorem coordL_null (hz : z ∈ slab) :
    R.coordMetric z (P.coordL θ z) (P.coordL θ z) = 0 := by
  rw [R.coordMetric_apply,P.push_coordL θ hz,P.null]

theorem coordL_normalized (hz : z ∈ slab) :
    R.coordMetric z (P.coordL θ z) (R.coordT z) = -1 := by
  rw [R.coordMetric_apply,P.push_coordL θ hz,R.coordT_push hz,P.normalized]

theorem phase_derivative (hz : z ∈ slab) (w : Model) :
    fderivWithin ℝ (fun u : Model => P.normalChart θ u.1 u.2 0) slab z w =
      (P.b θ (R.Y z))⁻¹ * R.coordMetric z (P.coordL θ z) w := by
  let f := fun u : Model => P.normalChart θ u.1 u.2 0
  have he : EqOn f (P.u θ ∘ R.Y) slab := fun _ h => P.normalChart_phase θ h
  have hd : MDifferentiableWithinAt D A R.Y slab z :=
    (R.Y_smooth z hz).mdifferentiableWithinAt (by simp)
  have hc := mfderiv_comp_mfderivWithin z ((P.setting θ).smooth_u.mdifferentiable _)
    hd (slab_unique z hz).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hc
  rw [fderivWithin_congr he (he hz),hc,R.coordMetric_apply,P.push_coordL θ hz,
    R.frame_eq_mfderivWithin_Y hz]
  exact P.differential _ _ _

theorem coordL_normal (hz : z ∈ slab) (w : Model) :
    R.coordMetric z (P.coordL θ z) w = 0 ↔
      fderivWithin ℝ (fun u : Model => P.normalChart θ u.1 u.2 0) slab z w = 0 := by
  rw [P.phase_derivative θ hz,mul_eq_zero]
  simp [(P.positive θ (R.Y z)).ne']

end Curvature.Registration.UnitPhase
