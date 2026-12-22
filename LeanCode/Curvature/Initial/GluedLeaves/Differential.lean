import Curvature.Initial.OverlapCylinder
import Curvature.Initial.SelectedCutoff
import Curvature.Initial.StripParabolic.Transport
import Curvature.Initial.GlobalHeight

/-!
# Differential of the uncut graph error

Compute the Euclidean covector in the orthogonal graph coordinates.
The inverse speed costs at most 8/7 on the whole open strip.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GluedLeaves
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope vertical horizontal)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open SelectedCutoff (cost cost_nonneg)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open GlobalHeight (height Y inverse)
open RicciCoordinates (form)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {L C ε : ℝ} {w : Sphere} {x : Ambient} {g : Field} {u : Seed}

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

open ForcedStrip (Phase S2)
open Continuity (box)
open Parabolic.Graph (point_norm_sq)
open Parabolic.Continuation (remainder)
variable {F : Phase} {M : ℝ} {z : Label}

private theorem linear_bound (y v : Plane) (t b δ : ℝ)
    (ht : 7/8 ≤ t) (hd : ‖y‖ + |t-1| ≤ δ) (hp : 0 ≤ δ) :
    |t⁻¹ * (b-⟪y,v⟫) - b| ≤ (8/7 * δ) * ‖point v b‖ := by
  have ht' : 0 < t := by linarith
  have hb : |b| ≤ ‖point v b‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [sq_abs,point_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hv : ‖v‖ ≤ ‖point v b‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [point_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [show t⁻¹ * (b-⟪y,v⟫) - b = -((⟪y,v⟫+(t-1)*b)/t) by field_simp; ring,
    abs_neg,abs_div,abs_of_pos ht']
  refine (div_le_div_of_nonneg_right ((abs_add_le ..).trans ?_) ht'.le).trans
    (show (δ*‖point v b‖)/t ≤ _ from ?_)
  · rw [abs_mul]
    exact (add_le_add ((abs_real_inner_le_norm y v).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans
      ((add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) ht).trans_eq (by ring)

theorem differential (h : S2 F) (hz : z ∈ box 2) (hx : F.X w z ∈ F.inside w)
    (v : Plane) (b : ℝ) :
    Optical.Dx (R F) w (F.X w z) (euclideanOperator (F.Q w) (point v b)) =
      (F.dt w z)⁻¹ * (b - ⟪slope (F.f w) z,v⟫) - b := by
  have hm : F.S w ∈ 𝓝 (F.X w z) :=
    mem_of_superset ((F.open_inside w).mem_nhds hx) fun _ hy => hy.1
  have he : (fun y => R F (y,w)) = (fun y => F.u (y,w)) - ⇑(innerSL ℝ w.val) :=
    funext fun _ => congrArg (_ - ·) (real_inner_comm _ _)
  have hd := ((h.smooth_u w).contDiffAt hm).differentiableAt (by simp)
  have hu := StripParabolic.Transport.du (F.pre w)
    (show EqOn (F.f w) (F.f w) (box 2) from fun _ _ => rfl) h hz (point v b)
  rw [Continuity.direction_point,Phase.du,fderivWithin_of_mem_nhds hm] at hu
  rw [Optical.Dx,he,(hd.hasFDerivAt.sub (innerSL ℝ w.val).hasFDerivAt).fderiv,
    _root_.sub_apply,hu,innerSL_apply_apply,real_inner_comm _ w.val,
    Local.height_axis (F.orthogonal w) (F.last w)]

theorem uncut (h : S2 F)
    (hh : OverlapCylinder.Result (F.f w) (F.dt w) M ε) (hx : x ∈ F.inside w) :
    |R F (x,w)| ≤ M*ε ∧ ‖Optical.Dx (R F) w x‖ ≤ 8/7 * (M*ε) := by
  obtain ⟨z,hz,rfl⟩ := hx.1
  have h₀ := hh.value hz
  have hp := (abs_nonneg _).trans h₀
  have hd : ‖slope (F.f w) z‖ + |F.dt w z - 1| ≤ M*ε := by
    linarith only [hh.bound z hz,abs_nonneg (remainder (F.f w) z)]
  have ht : 7/8 ≤ F.dt w z := by
    linarith only [hh.small,hd,norm_nonneg (slope (F.f w) z),(abs_le.mp
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hd)).1]
  constructor
  · rw [R,F.u_X w hz,F.height_X,abs_sub_comm]
    exact h₀
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨v,rfl⟩ := (Local.iso (F.orthogonal w)).surjective v
  rw [Local.iso_apply,Local.norm_map (F.orthogonal w),Real.norm_eq_abs,
    ← Parabolic.Graph.point_split v,differential h hz hx]
  exact linear_bound _ _ _ _ _ ht hd hp

end Curvature.Initial.GluedLeaves
