import Curvature.Initial.Continuity.Prefix
import Curvature.Parabolic.Graph.Identities.Coordinates

/-!
# Ambient differentiation in the strip coordinates

For Definition 45.1(A3), `st:initial-cont:setting`, the inverse
differential uses the supplied speed and the spatial slope. Applying
it after the within-strip differential makes sense on both faces,
including a singleton prefix with a nondegenerate parent.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity
open Parabolic.Graph
open Sobolev (axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} {f dt : Label → ℝ} {w : Label}

def direction (f dt : Label → ℝ) (w : Label) (v : Ambient) : Label :=
  ((dt w)⁻¹ * ⟪q (slope f w),v⟫,horizontal v)

def cartesian (c : ℝ) (f dt : Label → ℝ) (U : Label → E) (v : Ambient) (w : Label) :=
  fderivWithin ℝ U (box c) w (direction f dt w v)

def jet (c : ℝ) (f dt : Label → ℝ) (U : Label → E) : List Ambient → Label → E
  | [] => U
  | v :: l => cartesian c f dt (jet c f dt U l) v

theorem direction_point (f dt : Label → ℝ) (w : Label) (y : Plane) (z : ℝ) :
    direction f dt w (point y z) = ((dt w)⁻¹ * (z - ⟪slope f w,y⟫),y) := by
  rw [direction,q_pair,vertical_point,horizontal_point]

theorem direction_vertical (f dt : Label → ℝ) (w : Label) :
    direction f dt w (point 0 1) = ((dt w)⁻¹,0) := by simp [direction_point]

theorem direction_horizontal (f dt : Label → ℝ) (w : Label) (i : Fin 2) :
    direction f dt w (point (axis i) 0) = (-(dt w)⁻¹ * slope f w i,axis i) := by
  simp [direction_point,axis,EuclideanSpace.inner_single_right]

namespace Prefix
variable (h : Prefix b f dt)

theorem graph_smooth : ContDiffOn ℝ ∞ (Φ f) (box h.cap) :=
  pointMap.contDiff.comp_contDiffOn (contDiffOn_snd.prodMk h.smooth)

theorem smooth_slope : ContDiffOn ℝ ∞ (slope f) (box h.cap) :=
  (contDiffOn_piLp 2).mpr fun i => (smooth_spatial h.cap_pos h.smooth i).1

theorem smooth_q : ContDiffOn ℝ ∞ (fun w => q (slope f w)) (box h.cap) :=
  pointMap.contDiff.comp_contDiffOn (h.smooth_slope.neg.prodMk contDiffOn_const)

theorem height_derivative (hw : w ∈ box h.cap) (v : Label) :
    fderivWithin ℝ f (box h.cap) w v = dt w * v.1 + ⟪slope f w,v.2⟫ := by
  have hd := (h.smooth.differentiableOn (by simp) w hw).hasFDerivWithinAt
  have hm : MapsTo (fun y => (w.1,y)) univ (box h.cap) := fun _ hy => ⟨hw.1,hy⟩
  have he := hd.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2).hasFDerivWithinAt hm
  have hs : fderivWithin ℝ f (box h.cap) w (0,v.2) = ⟪slope f w,v.2⟫ := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v.2]
    conv_rhs => rw [← Sobolev.sum_coord_axis v.2]
    change (fderivWithin ℝ f (box h.cap) w ∘L ContinuousLinearMap.inr ℝ ℝ Plane)
      (∑ i, v.2 i • axis i) = _
    simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : slope f w i = fderivWithin ℝ f (box h.cap) w (0,axis i) :=
      ((he.hasFDerivAt univ_mem).hasLineDerivAt (axis i)).lineDeriv
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,← hi]
    simp [axis,EuclideanSpace.inner_single_right]
  conv_lhs => arg 2; rw [show v = v.1 • ((1:ℝ),(0:Plane)) + (0,v.2) by ext <;> simp]
  rw [map_add,map_smul,smul_eq_mul,← h.dt_eq hw,hs,mul_comm]

theorem inverse_direction_at (hm : w ∈ box h.cap) (hp : dt w ≠ 0) (v : Ambient) :
    fderivWithin ℝ (Φ f) (box h.cap) w (direction f dt w v) = v := by
  have hd := (h.smooth.differentiableOn (by simp) w hm).hasFDerivWithinAt
  have he := pointMap.hasFDerivAt.comp_hasFDerivWithinAt w
    ((hasFDerivAt_snd.hasFDerivWithinAt).prodMk hd)
  change fderivWithin ℝ (pointMap ∘ fun z => (z.2,f z)) (box h.cap) w _ = _
  rw [he.fderivWithin (box_unique h.cap_pos _ hm)]
  change point (horizontal v) (fderivWithin ℝ f (box h.cap) w (direction f dt w v)) = v
  rw [h.height_derivative hm,direction,q_pair]
  simp only [mul_inv_cancel_left₀ hp,sub_add_cancel,point_split]

theorem inverse_direction (hw : w ∈ box b) (v : Ambient) :
    fderivWithin ℝ (Φ f) (box h.cap) w (direction f dt w v) = v :=
  h.inverse_direction_at (box_mono h.le_cap hw) (h.positive _ hw).ne' v

theorem cartesian_pull (hw : w ∈ box b) (v : Ambient) {U : Ambient → E}
    (hu : DifferentiableAt ℝ U (Φ f w)) :
    cartesian h.cap f dt (U ∘ Φ f) v w = fderiv ℝ U (Φ f w) v := by
  have hm := box_mono h.le_cap hw
  have hd := (h.graph_smooth.differentiableOn (by simp) _ hm).hasFDerivWithinAt
  rw [cartesian,(hu.hasFDerivAt.comp_hasFDerivWithinAt w hd).fderivWithin (box_unique h.cap_pos _ hm),
    ContinuousLinearMap.comp_apply,h.inverse_direction hw]

theorem smooth_direction (hw : w ∈ box b) (v : Ambient) :
    ContDiffWithinAt ℝ ∞ (fun z => direction f dt z v) (box h.cap) w := by
  have hm := box_mono h.le_cap hw
  exact (((h.smooth_dt w hm).inv (h.positive _ hw).ne').mul
    ((h.smooth_q w hm).inner ℝ contDiffWithinAt_const)).prodMk contDiffWithinAt_const

theorem smooth_jet (hw : w ∈ box b) {U : Label → E}
    (hu : ContDiffWithinAt ℝ ∞ U (box h.cap) w) (l : List Ambient) :
    ContDiffWithinAt ℝ ∞ (jet h.cap f dt U l) (box h.cap) w := by
  induction l with
  | nil => exact hu
  | cons v l ih =>
    exact ih.fderivWithin_right_apply (h.smooth_direction hw v) (box_unique h.cap_pos)
      (by simp) (box_mono h.le_cap hw)

theorem continuous_jet {U : Label → E} (hu : ContDiffOn ℝ ∞ U (box h.cap)) (l : List Ambient) :
    ContinuousOn (jet h.cap f dt U l) (box b) :=
  fun _ hw => (h.smooth_jet hw (hu _ (box_mono h.le_cap hw)) l).continuousWithinAt.mono
    (box_mono h.le_cap)

end Prefix
end Curvature.Initial.Continuity
