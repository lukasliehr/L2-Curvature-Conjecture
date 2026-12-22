import Curvature.Initial.CapIncrements.Coordinates

/-!
# Divided normal increments

The mean value bound handles the increment from the cap centre.
For the difference between the two caps, (P3) controls the value
while separation absorbs both orders of derivatives.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapIncrements
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart frame)
open Coercivity (velocity size smallDisk)
open DiagonalCaps (Geometry Caps)
open StructuredSymbol (Pair)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

def incrementCost (C₁ c : ℝ) := 2 * normalCost C₁ * c
def differenceCost (C₁ c₀ c₂ : ℝ) := max (normalCost C₁) (√(4*c₂/c₀))

variable (P : Pair) (h : CapTests.NormalHessian P.G P.C₁) (x : Space)

include h in
theorem increment_bound {ν : Sphere} (b : Frame ν) :
    Bound P.caps.c (incrementCost P.C₁ P.caps.c)
      (fun z => P.caps.scale⁻¹ • (P.G.N (omega P.caps b z) x - P.G.N ν x)) := by
  let V := fun y => P.G.N (chart b y) x
  let L : Space →L[ℝ] Space := P.caps.scale⁻¹ • ContinuousLinearMap.id ℝ Space
  have hc : 0 ≤ normalCost P.C₁ := (show (0:ℝ) ≤ 2 by norm_num).trans (normalCost_ge P.C₁_ge)
  have he (v : Space) : L v = P.caps.scale⁻¹ • v := rfl
  have hr (v : Space) : P.caps.scale * ‖L v‖ ≤ ‖v‖ := by
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr P.caps.scale_pos.le),
      mul_inv_cancel_left₀ P.caps.scale_pos.ne']
  have ht := unscaled P h x b
  have hv : V 0 = P.G.N ν x := by simp only [V,NarrowCap.chart_zero]
  have hw : (fun z => P.caps.scale⁻¹ • (P.G.N (omega P.caps b z) x - P.G.N ν x)) =
      (fun z => L (V (P.caps.scale • z)) + -L (V 0)) := by
    funext z
    rw [he,he,hv,smul_sub,sub_eq_add_neg]
    rfl
  rw [hw]
  refine ht.rescale P.caps L (-L (V 0)) hr ?_ ?_
  · unfold incrementCost
    nlinarith [P.caps.radius]
  intro z hz
  have hd (y) (hy : y ∈ smallDisk) : DifferentiableAt ℝ V y :=
    (ht.smooth y hy).differentiableAt (by simp)
  have hm (y) (hy : y ∈ smallDisk) : ‖fderiv ℝ V y‖ ≤ 2 * normalCost P.C₁ :=
    op_norm _ hc (ht.first y hy)
  have hi := (convex_closedBall (0:Plane) (π/2)).norm_image_sub_le_of_norm_fderiv_le
    hd hm (mem_closedBall_self (by positivity)) (scale_mem P.caps hz)
  rw [sub_zero,norm_smul,Real.norm_of_nonneg P.caps.scale_pos.le] at hi
  change ‖L (V (P.caps.scale • z)) + -L (V 0)‖ ≤ _
  rw [← sub_eq_add_neg,← map_sub,he,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr P.caps.scale_pos.le),inv_mul_le_iff₀ P.caps.scale_pos]
  exact hi.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mem_closedBall_zero_iff.mp hz) P.caps.scale_pos.le)
    (mul_nonneg (by norm_num) hc)).trans_eq (by unfold incrementCost; ring))

theorem difference_value {w z : Sphere} (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap) :
    ‖P.d⁻¹ • (P.G.N w x - P.G.N z x)‖ ≤ differenceCost P.C₁ P.c₀ P.c₂ := by
  let D := P.G.pair w z 1 1 one_pos one_pos
  have hx : x ∈ D.U := ⟨mem_univ _,P.h_pos hw hz x⟩
  have ha : P.c₀ ≤ 1 + D.s x := (P.p3.bounds x w hw z hz).1
  have hb : D.H P.d x ≤ P.c₂ :=
    (div_le_iff₀ (sq_pos_of_pos P.d_pos)).mpr (P.p3.bounds x w hw z hz).2.2
  rw [D.H_eq,D.S_eq P.d_pos hx] at hb
  have he := (mul_le_mul_of_nonneg_left ha
    (show 0 ≤ P.G.metric.length x (D.R P.d x)^2/2 by positivity)).trans hb
  refine le_trans (b := √(4*P.c₂/P.c₀)) ?_ (le_max_right ..)
  apply Real.le_sqrt_of_sq_le
  change ‖D.R P.d x‖^2 ≤ _
  rw [le_div_iff₀ P.p3.positive.1]
  have ht := mul_le_mul_of_nonneg_right (norm_square P.G x (D.R P.d x)) P.p3.positive.1.le
  linarith

theorem separation : P.caps.scale ≤ P.d :=
  (le_mul_of_one_le_left P.caps.scale_pos.le
    (show 1 ≤ P.pair.L by linarith [P.pair.lower,P.caps.radius])).trans P.pair.separated

theorem difference_scale (v : Space) : P.caps.scale * ‖P.d⁻¹ • v‖ ≤ ‖v‖ := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr P.d_pos.le),← mul_assoc,← div_eq_mul_inv]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one P.d_pos).mpr (separation P))

include h

theorem left_bound (b : Frame P.pair.left.center) {w : Sphere} (hw : w ∈ P.pair.right.cap) :
    Bound P.caps.c (differenceCost P.C₁ P.c₀ P.c₂)
      (fun z => P.d⁻¹ • (P.G.N (omega P.caps b z) x - P.G.N w x)) := by
  let L : Space →L[ℝ] Space := P.d⁻¹ • ContinuousLinearMap.id ℝ Space
  have he (v : Space) : L v = P.d⁻¹ • v := rfl
  simpa only [he,← sub_eq_add_neg,← smul_sub,omega] using!
    (unscaled P h x b).rescale P.caps L (-L (P.G.N w x)) (difference_scale P)
      (le_max_left _ (√(4*P.c₂/P.c₀))) (fun z hz => by
        rw [← sub_eq_add_neg,← map_sub,he]
        exact difference_value P x (omega_mem P.caps b hz) hw)

theorem right_bound (b : Frame P.pair.right.center) {w : Sphere} (hw : w ∈ P.pair.left.cap) :
    Bound P.caps.c (differenceCost P.C₁ P.c₀ P.c₂)
      (fun z => P.d⁻¹ • (P.G.N w x - P.G.N (omega P.caps b z) x)) := by
  let L : Space →L[ℝ] Space := P.d⁻¹ • ContinuousLinearMap.id ℝ Space
  have he (v : Space) : L v = P.d⁻¹ • v := rfl
  simpa only [neg_apply,he,neg_add_eq_sub,← smul_sub,omega] using!
    (unscaled P h x b).rescale P.caps (-L) (L (P.G.N w x))
      (fun v => by rw [neg_apply,norm_neg,he]; exact difference_scale P v)
      (le_max_left _ (√(4*P.c₂/P.c₀))) (fun z hz => by
        rw [neg_apply,neg_add_eq_sub,← map_sub,he]
        exact difference_value P x hw (omega_mem P.caps b hz))

end Curvature.Initial.CapIncrements
