import Curvature.Initial.LapseRecovery.Model

/-!
# Pointwise lapse estimates on a normalized prefix

Both directions of the Hessian estimate are needed. The projection
estimates also give the separate trace bounds on the tangential and
normal parts of the lapse differential.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame length a Na gradA covVector projection
  gradLength tangentLength bulk leafSup)
open SpatialBounds (thetaSize vSharp vLength DqLength DvLength D2aLength)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c ε C : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}

variable {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
    (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

local notation "α" => a g' f' dt'
local notation "δ" => gradLength c' g' f' dt'
local notation "θ" => thetaSize c' g' f' dt'
local notation "T" => tangentLength c' g' f' dt'
local notation "V" => vLength c' g' f' dt'
local notation "q" => Na c' g' f' dt'
local notation "∂q" => DqLength c' g' f' dt'
local notation "∂v" => DvLength c' g' f' dt'
local notation "∂²a" => D2aLength c' g' f' dt'

include H

theorem v_square (hw : w ∈ box b) : V w ^ 2 = δ w ^ 2 - q w ^ 2 := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  exact Model.v_square h H.prefix he hw

theorem v_le (hw : w ∈ box b) : V w ≤ δ w :=
  le_of_sq_le_sq ((v_square H hw).trans_le (sub_le_self _ (sq_nonneg _))) (Real.sqrt_nonneg _)

theorem q_le (hw : w ∈ box b) : |q w| ≤ δ w := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [sq_abs]
  linarith only [v_square H hw,sq_nonneg (V w)]

theorem grad_le (hw : w ∈ box b) : δ w ≤ V w + |q w| := by
  have hv : 0 ≤ V w := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [add_sq,sq_abs]
  linarith only [v_square H hw,mul_nonneg hv (abs_nonneg (q w))]

theorem D2a_le (hw : w ∈ box b) : ∂²a w ≤ T w + 9 * θ w * δ w := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  have hh := Intrinsic.d2a_le (PrefixTilt.Model.level h) (PrefixTilt.Model.ortho h (Φ f' w))
    (h.maps_original hw)
  rwa [Model.d2a_eq h H.prefix he hw,PrefixTilt.Model.hess_eq h H.prefix he hw,
    PrefixTilt.Model.second_eq h H.prefix hw,PrefixTilt.Model.da_eq h H.prefix he hw] at hh

theorem Dq_le (hw : w ∈ box b) : ∂q w ≤ 9 * T w + 9 * θ w * δ w := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  have hh := Intrinsic.dq_le (PrefixTilt.Model.level h) (PrefixTilt.Model.ortho h (Φ f' w))
    (h.maps_original hw)
  rwa [Model.dq_eq h H.prefix he hw,PrefixTilt.Model.hess_eq h H.prefix he hw,
    PrefixTilt.Model.second_eq h H.prefix hw,PrefixTilt.Model.da_eq h H.prefix he hw] at hh

theorem Dv_le (hw : w ∈ box b) : ∂v w ≤ 36 * T w + 324 * θ w * δ w + 24 * δ w ^ 2 := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  have hh := Intrinsic.dv_le (PrefixTilt.Model.level h) (PrefixTilt.Model.ortho h (Φ f' w))
    (h.maps_original hw) (by
      rw [PrefixTilt.Model.lapse_eq h (h.maps_original hw),h.lapse_at he hw]
      exact (H.lapse _ hw).1)
  rwa [Model.dv_eq h H.prefix he hw,PrefixTilt.Model.hess_eq h H.prefix he hw,
    PrefixTilt.Model.second_eq h H.prefix hw,PrefixTilt.Model.da_eq h H.prefix he hw] at hh

theorem tangent_le (hw : w ∈ box b) : T w ≤ 9 * ∂²a w + 9 * ∂q w + 36 * θ w * δ w := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  have hh := Intrinsic.hess_le (PrefixTilt.Model.level h) (PrefixTilt.Model.ortho h (Φ f' w))
    (h.maps_original hw)
  rwa [Model.d2a_eq h H.prefix he hw,Model.dq_eq h H.prefix he hw,
    PrefixTilt.Model.hess_eq h H.prefix he hw,PrefixTilt.Model.second_eq h H.prefix hw,
    PrefixTilt.Model.da_eq h H.prefix he hw] at hh

theorem M2_v : leafSup b g' f' 2 V ≤ leafSup b g' f' 2 δ := by
  refine iSup₂_le fun s hs => le_iSup₂_of_le s hs (eLpNorm_mono fun y => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ V (s,y) from Real.sqrt_nonneg _)]
  exact (v_le H (show (s,y) ∈ box b from ⟨hs,trivial⟩)).trans (le_abs_self _)

theorem M2_q : leafSup b g' f' 2 q ≤ leafSup b g' f' 2 δ := by
  refine iSup₂_le fun s hs => le_iSup₂_of_le s hs (eLpNorm_mono fun y => ?_)
  exact (q_le H (show (s,y) ∈ box b from ⟨hs,trivial⟩)).trans (le_abs_self _)

end Curvature.Initial.LapseRecovery
