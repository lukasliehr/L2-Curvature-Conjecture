import Curvature.Initial.PacketSobolev.Partial

/-!
# Uniform operator estimates for the first two spatial derivatives

Lemma `st:scalar-assembly:selected-packet:words`. The bound on a
leaf follows by applying (G6) to each smooth Cartesian partial.
In particular its representative is fixed even on exceptional levels.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketSobolev
open Angular (Sphere Space)
open PacketInput (Parameters Input H2real)
open DiagonalCaps (Geometry H1real)
open Sobolev (L2Class Hs axis)

variable {ι : Type} [Fintype ι] {f : Space → EuclideanSpace ℝ ι}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {P : Parameters} {ε : ℝ} (D : Input P ε)

include hs hc

theorem two_two : eLpNorm (fderiv ℝ f) 2 volume ≤ 3 * H2real f := by
  refine axes (by norm_num) _ (part f) (fun j => (part_smooth hs j).continuous.aestronglyMeasurable)
    (fun x => norm_le _) (fun j => ?_)
  exact (one_two (part_smooth hs j) (hc.fderiv_apply ℝ (axis j))).trans (part_one hs hc j)

theorem two_four : eLpNorm (fderiv ℝ f) 4 D.geometry.volumeG ≤ 4 * (3 * (interpolation * H2real f)) := by
  refine (to_metric D.geometry (by norm_num) _).trans (mul_le_mul_right ?_ _)
  refine axes (by norm_num) _ (part f) (fun j => (part_smooth hs j).continuous.aestronglyMeasurable)
    (fun x => norm_le _) (fun j => ?_)
  exact (one_four (part_smooth hs j) (hc.fderiv_apply ℝ (axis j))).trans
    (mul_le_mul_right (part_one hs hc j) _)

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
theorem two_second :
    eLpNorm (fderiv ℝ (fderiv ℝ f)) 2 D.geometry.volumeG ≤ 4 * (3 * (3 * H2real f)) := by
  refine (to_metric D.geometry (by norm_num : (1:ℝ≥0∞) ≤ 2) (fderiv ℝ (fderiv ℝ f))).trans
    (mul_le_mul_right ?_ _)
  refine axes (by norm_num) _ (fun j => fderiv ℝ (part f j))
    (fun j => ((part_smooth hs j).continuous_fderiv (by simp)).aestronglyMeasurable)
    (second_le hs) (fun j => ?_)
  exact (derivative_two (part_smooth hs j) (hc.fderiv_apply ℝ (axis j))).trans
    (mul_le_mul_right (part_one hs hc j) _)

theorem trace (w : Sphere) :
    D.geometry.traceSup w f ≤ ENNReal.ofReal P.C * H1real f := by
  refine (le_iSup (fun u => D.geometry.traceSup u f) w).trans
    ((D.g6.real f (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)) hc).trans ?_)
  refine (mul_le_mul_left (mul_le_mul_right
    (ENNReal.rpow_le_rpow (one_two hs hc) (by norm_num : (0:ℝ) ≤ 1/2)) _) _).trans_eq ?_
  rw [mul_assoc,← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

theorem two_leaf (w : Sphere) :
    D.geometry.traceSup w (fderiv ℝ f) ≤ 3 * (ENNReal.ofReal P.C * H2real f) := by
  refine iSup_le fun s => ?_
  refine axes (by norm_num) _ (fun j (x : D.geometry.level w s) => part f j x.val)
    (fun j => ((part_smooth hs j).continuous.comp continuous_subtype_val).aestronglyMeasurable)
    (fun x => norm_le _) (fun j => ?_)
  refine le_trans (b := D.geometry.traceSup w (part f j)) (le_iSup
    (fun t => eLpNorm (fun x : D.geometry.level w t => part f j x.val) 2 (D.geometry.area w t)) s) ?_
  exact (trace (part_smooth hs j) (hc.fderiv_apply ℝ (axis j)) D w).trans
    (mul_le_mul_right (part_one hs hc j) _)

end Curvature.Initial.PacketSobolev
