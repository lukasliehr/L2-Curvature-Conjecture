import Curvature.Initial.SelectedRound.Mixed

/-!
# Operator bounds from great circles

In `st:initial-bounds:selected-phase:angular`, use one bound
for the angular, mixed and second jets. The sign of a tangent
vector is part of the corresponding great-circle direction.
-/

open Filter Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedRound
open Angular (Sphere planeAt identifyPlane tangentIncl)
open Parabolic.Graph (Ambient)
open ForcedStrip (Direction)
open SelectedAngular (Seed ArcBounds Pointwise jet mixed hessian)
open Coercivity (radial radial_smooth radial_unit symbol symbol_apply)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {V : Seed} {x : Ambient} {w : Sphere} {M : ℝ}
    (hs : ContMDiffAt ((𝓘(ℝ,Ambient)).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ V (x,w))
    (h : ArcBounds V w x M)
include hs h

theorem angular_bound : ‖Optical.angular V w x‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm ((abs_nonneg _).trans h.value) ?_
  intro v hv
  have he := jet_apply (nearby hs).self_of_nhds (direction v hv)
  rw [tangent_vector] at he
  rw [Real.norm_eq_abs,← he]
  exact h.first _

theorem mixed_bound (v : Ambient) (e : planeAt w) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) :
    |mixed V w x v e| ≤ M := by
  have ht := mixed_eq hs v (direction e he)
  rw [tangent_vector] at ht
  rw [ht,← Real.norm_eq_abs]
  exact ((fderiv ℝ (jet V w (direction e he) 1) x).le_of_opNorm_le
    (h.mixed _) v).trans_eq (by rw [hv,mul_one])

theorem pointwise : Pointwise V w x M :=
  ⟨h.value,angular_bound hs h,second hs h,h.spatial,mixed_bound hs h⟩

end Curvature.Initial.SelectedRound
