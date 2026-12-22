import Curvature.Initial.SeedChart.Derivative

/-!
# Global diffeomorphism and determinant of the seed chart

The perturbation is itself the chart of the angular deviation.
The global inverse theorem applies at the original size b,
including b = 0 and b = 1/8.
-/

open Filter Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SeedChart
open Angular (Sphere planeAt identifyPlane tangentIncl)
open Parabolic.Graph (Ambient)
open SelectedAngular (Seed globalSize mixed mixedSize)
open Bounds (Φ deviation)
open Optical (Dx angular)
open Inversion (flat flat_smooth_phase)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {u : Seed} {b : ℝ} (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ u)
    (hb : b ∈ Icc (0:ℝ) (1/8))
    (h : globalSize (deviation u) ≤ ENNReal.ofReal b)
include hs hb h

theorem derivative (w : Sphere) (x : Ambient) :
    ‖fderiv ℝ (Φ u w) x - ContinuousLinearMap.id ℝ Ambient‖ ≤ b := by
  rw [derivative_error hs]
  exact small_chart (deviation_smooth hs) hb.1 h w x

theorem chart (w : Sphere) : Result u w b := by
  have hD := deviation_smooth hs
  have hu := smooth hD w
  have ht := small_chart hD hb.1 h w
  have hb' : b < 1 := hb.2.trans_lt (by norm_num)
  obtain ⟨G,hl,hr,hG,_,hd,_⟩ := global_inverse hu hb.1 hb' ht
  have hp := perturbation_derivative (hu.differentiable (by simp)) ht
  rw [← chart_add hs w] at hl hr hd hp
  exact ⟨smooth hs w,⟨G,hl,hr,hG⟩,derivative hs hb h w,hp,fun x => (hd x).2.1,fun x => (hd x).1⟩

end Curvature.Initial.SeedChart
