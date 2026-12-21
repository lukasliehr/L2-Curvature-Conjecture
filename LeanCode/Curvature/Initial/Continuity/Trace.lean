import Curvature.Initial.Continuity.Frame
import Curvature.Initial.Continuity.Smooth
import Curvature.Initial.Local.Ambient

/-!
# The ambient extension of the second form

For `st:initial-cont:setting` (A3), decompose the projected direction
in the two graph tangent vectors. This proves agreement of both
forms and of their two trace conventions, also at the boundary.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.Prefix
open Parabolic.Graph
open RicciCoordinates (form form_apply form_axis)
open Sobolev (axis sum_coord_axis)

variable {b : ℝ} {f dt : Label → ℝ} {w : Label} {g k : Field}
    (h : Prefix b f dt) (hd : Local.SmoothData g k)
include hd

theorem normal_spatial (hw : w ∈ box b) (i : Fin 2) :
    fderivWithin ℝ (Parabolic.Graph.normal g f) (box h.cap) w (0,axis i) =
      spatial i (Parabolic.Graph.normal g f) w := by
  have hh := ((h.smooth_normal hd.metric hd.positive).differentiableOn
    (by simp) _ (box_mono h.le_cap hw)).hasFDerivWithinAt
  have hm : MapsTo (fun y => (w.1,y)) univ (box h.cap) :=
    fun _ hy => ⟨(box_mono h.le_cap hw).1,hy⟩
  have he := hh.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2).hasFDerivWithinAt hm
  exact ((he.hasFDerivAt univ_mem).hasLineDerivAt (axis i)).lineDeriv.symm

theorem normal_projected (hw : w ∈ box b) (v : Ambient) :
    covVector h.cap g f dt (Parabolic.Graph.normal g f) w (projection g f w v) =
      ∑ i, projected g f w v i • nabla g f i (Parabolic.Graph.normal g f) w := by
  have he : direction f dt w (projection g f w v) =
      ∑ i, projected g f w v i • ((0:ℝ),axis i) := by
    rw [direction,conormal_proj hd.positive,mul_zero]
    simpa only [map_sum,map_smul,ContinuousLinearMap.inr_apply,projected_apply] using
      (congrArg (ContinuousLinearMap.inr ℝ ℝ Plane) (sum_coord_axis (projected g f w v))).symm
  have hh := connection_eq_christoffel hd.patch.metric₂ hd.metric.contDiffOn
    (mem_univ (Φ f w))
  rw [covVector,cartesian,he,christ,hh,← expand_projection hd.positive v]
  simp only [nabla,hh,map_sum,map_smul,sum_apply,smul_apply,h.normal_spatial hd hw,smul_add,
    Finset.sum_add_distrib]

theorem theta_projected (hw : w ∈ box b) (u v : Ambient) :
    thetaExt h.cap g f dt w u v =
      form (theta g f w) (projected g f w u) (projected g f w v) := by
  rw [thetaExt,h.normal_projected hd hw,← expand_projection hd.positive v]
  conv_rhs => rw [form_apply]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,
    theta,Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem theta_tangent (hw : w ∈ box b) (i j : Fin 2) :
    thetaExt h.cap g f dt w (X (slope f w) i) (X (slope f w) j) = theta g f w i j := by
  rw [h.theta_projected hd hw,projected_X hd.positive,projected_X hd.positive]
  exact form_axis _ _ _

theorem theta_normal (hw : w ∈ box b) (v : Ambient) :
    thetaExt h.cap g f dt w (Parabolic.Graph.normal g f w) v = 0 ∧
    thetaExt h.cap g f dt w v (Parabolic.Graph.normal g f w) = 0 := by
  have he : projected g f w (Parabolic.Graph.normal g f w) = 0 := by
    rw [projected_apply,projection_N g f hd.positive,map_zero]
  simp only [h.theta_projected hd hw,he,map_zero,zero_apply,and_self]

theorem mean_eq (hw : w ∈ box b) : meanExt h.cap g f dt w = mean g f w := by
  unfold meanExt mean Parabolic.Graph.trace
  simp_rw [h.theta_projected hd hw,form_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Finset.mul_sum,projected_gram hd.positive,mul_comm]

end Curvature.Initial.Continuity.Prefix
