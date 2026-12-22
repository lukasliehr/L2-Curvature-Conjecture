import Curvature.Initial.LapseRecovery.Bulk
import Curvature.Initial.LapseRecovery.Continuity
import Curvature.Initial.LapseRecovery.Sizes

/-!
# Recovering the first two spatial derivatives of the lapse

The four tangent norms and the two fourth-power costs first
control the lapse differential, the projected ambient Hessian,
and the entire derivative of the tangential gradient.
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

local notation "R₀" => R b c' g' f' dt'

include H

theorem leaf_grad : leafSup b g' f' 2 δ ≤ leafSup b g' f' 2 V + leafSup b g' f' 2 q := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  refine iSup₂_le fun s hs => ?_
  have hv := Parabolic.Graph.slice_continuous (v_continuous h H.prefix) hs
  have hq := Parabolic.Graph.slice_continuous (q_continuous h H.prefix) hs
  have hm := eLpNorm_add_le (μ := Continuity.area g' f' s)
    hv.aestronglyMeasurable hq.norm.aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_norm] at hm
  refine le_trans ?_ (hm.trans (add_le_add (le_iSup₂_of_le s hs le_rfl)
    (le_iSup₂_of_le s hs le_rfl)))
  apply eLpNorm_mono
  intro y
  rw [Real.norm_of_nonneg (show 0 ≤ δ (s,y) from Real.sqrt_nonneg _),Pi.add_apply,Real.norm_eq_abs]
  exact (grad_le H (show (s,y) ∈ box b from ⟨hs,trivial⟩)).trans (le_abs_self _)

theorem bulk_tangent :
    bulk b g' f' 2 T ≤ 9 * bulk b g' f' 2 ∂²a + 9 * bulk b g' f' 2 ∂q +
      36 * bulk b g' f' 4 θ * bulk b g' f' 4 δ := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  have hu := (continuousOn_const (c := (9:ℝ))).mul (Dv_continuous h H.prefix he).2
  have hv := (continuousOn_const (c := (9:ℝ))).mul (Dq_continuous h H.prefix)
  have hz := (continuousOn_const (c := (36:ℝ))).mul ((theta_continuous H).mul (grad_continuous H))
  have hi := Bulk.mono H.prefix g' (F := T)
    (G := fun w => 9 * ∂²a w + 9 * ∂q w + 36 * (θ w * δ w))
    (fun _ _ => Real.sqrt_nonneg _) (fun _ hw => by rw [← mul_assoc]; exact tangent_le H hw)
  refine hi.trans ((Bulk.add H.prefix g' (hu.add hv) hz).trans ?_)
  have hs := Bulk.scale (b := b) (f := f') g' (fun w => θ w * δ w) 36
  have ht := Bulk.scale (b := b) (f := f') g' ∂²a 9
  have hd := Bulk.scale (b := b) (f := f') g' ∂q 9
  norm_num at hs ht hd
  refine add_le_add ((Bulk.add H.prefix g' hu hv).trans ?_) ?_
  · erw [ht,hd]
  · erw [hs,mul_assoc]
    exact mul_le_mul_right (Bulk.product H.prefix g' (theta_continuous H) (grad_continuous H)) _

theorem leaf_grad_R : leafSup b g' f' 2 δ ≤ R₀ := (leaf_grad H).trans terms.1

theorem bulk_grad_R : bulk b g' f' 2 δ ≤ 3 * R₀ :=
  (bulk_da H).trans (mul_le_mul_right (leaf_grad_R H) _)

theorem tangent_R : bulk b g' f' 2 T ≤ 54 * R₀ := by
  obtain ⟨_,ha,hq,hθ,_⟩ := terms (b := b) (c := c') (g := g') (f := f') (dt := dt')
  refine (bulk_tangent H).trans ?_
  rw [mul_assoc (36:ℝ≥0∞)]
  exact (add_le_add (add_le_add (mul_le_mul_right ha _) (mul_le_mul_right hq _))
    (mul_le_mul_right hθ _)).trans_eq (by ring)

theorem Dv_R : bulk b g' f' 2 ∂v ≤ 2292 * R₀ := by
  obtain ⟨_,_,_,hθ,hd⟩ := terms (b := b) (c := c') (g := g') (f := f') (dt := dt')
  refine (bulk_Dv H).trans ?_
  rw [mul_assoc (324:ℝ≥0∞)]
  exact (add_le_add (add_le_add (mul_le_mul_right (tangent_R H) _)
    (mul_le_mul_right hθ _)) (mul_le_mul_right hd _)).trans_eq (by ring)

end Curvature.Initial.LapseRecovery
