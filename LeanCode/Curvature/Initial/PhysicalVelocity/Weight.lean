import Curvature.Initial.PhysicalVelocity.Metric
import Curvature.Initial.CubeVolume

/-!
# A single L³ weight for all the spatial derivatives

For `st:physical-metric:word-transfer:estimate`, the gradient
terms cost at most four times the input size. The remaining
term is supported in a cube of side length four.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed G n₁ δ)
open Sobolev (classicalGradient axis)

def weight (g h : Field) (x : Space) :=
  ‖classicalGradient (G g) x‖ + ‖classicalGradient (G h) x‖ +
    (closedBall 0 (3/2)).indicator (fun _ => d g h) x

theorem lower (g h : Field) (x : Space) :
    ‖classicalGradient (G g) x‖ + ‖classicalGradient (G h) x‖ ≤ weight g h x :=
  le_add_of_nonneg_right (indicator_nonneg (fun _ _ => d_nonneg g h) x)

theorem weight_nonneg (g h : Field) (x : Space) : 0 ≤ weight g h x :=
  (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (lower g h x)

theorem gradients (g h : Field) (x : Space) (i : I) :
    ‖fderiv ℝ (G g) x (axis i)‖ + ‖fderiv ℝ (G h) x (axis i)‖ ≤ weight g h x :=
  (add_le_add (PiLp.norm_apply_le (classicalGradient (G g) x) i)
    (PiLp.norm_apply_le (classicalGradient (G h) x) i)).trans (lower g h x)

theorem weight_inside (g h : Field) {x : Space} (hx : ‖x‖ ≤ 3/2) : d g h ≤ weight g h x := by
  rw [weight,indicator_of_mem (mem_closedBall_zero_iff.mpr hx)]
  exact le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem cube_bound : volume (closedBall (0:Space) (3/2)) ^ (1 / (3:ℝ)) ≤ 4 := by
  have hs : closedBall (0:Space) (3/2) ⊆ openCube 0 2 := by
    intro x hx i
    have hh := (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.mp hx)
    rw [Real.norm_eq_abs,abs_le] at hh
    simp only [PiLp.zero_apply]
    constructor <;> linarith
  refine (ENNReal.rpow_le_rpow (measure_mono hs) (by norm_num : (0:ℝ) ≤ 1/3)).trans ?_
  rw [cube_volume _ (by norm_num),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2*2),
    ← ENNReal.rpow_natCast_mul]
  norm_num

namespace Input
variable {g h : Field} {u : Seed} (D : Input g h u)
include D

theorem weight_measurable : Measurable (weight g h) := by
  have hm {a : Field} (ha : Inversion.Metric a) :
      Measurable (fun x => ‖classicalGradient (G a) x‖) :=
    (Sobolev.classicalGradient_continuous (ha.inverse.smooth.of_le (by simp))).norm.measurable
  exact ((hm D.data.physical).add (hm D.data.background)).add
    (measurable_const.indicator measurableSet_closedBall)

theorem first_lp :
    eLpNorm (fun x => ‖classicalGradient (G g) x‖ + ‖classicalGradient (G h) x‖) 3 volume ≤
      4 * δ g h := by
  have hm {a : Field} (ha : Inversion.Metric a) :
      AEStronglyMeasurable (fun x => ‖classicalGradient (G a) x‖) volume :=
    (Sobolev.classicalGradient_continuous (ha.inverse.smooth.of_le (by simp))).norm.aestronglyMeasurable
  refine (eLpNorm_add_le (hm D.data.physical) (hm D.data.background)
    (by norm_num : (1:ℝ≥0∞) ≤ 3)).trans ?_
  rw [eLpNorm_norm,eLpNorm_norm,δ,Inversion.N,Inversion.N,
    Inversion.n₁_defect,Inversion.n₁_defect,mul_add]
  refine add_le_add ?_ ?_
  · exact (gradient_lp D.data.physical.inverse.smooth).trans
      (le_trans le_add_self (le_mul_of_one_le_left zero_le (by norm_num)))
  · have hh : eLpNorm (classicalGradient (G h)) 3 volume ≤
        4 * eLpNorm (classicalGradient h) 3 volume := by
      rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (.of_forall (PhysicalTransfer.inverse_gradient D.data.background D.comparison)) _
    exact hh.trans (mul_le_mul_right ((gradient_lp D.data.background.smooth).trans le_add_self) _)

theorem weight_lp : eLpNorm (weight g h) 3 volume ≤ 8 * δ g h := by
  let W := fun x => ‖classicalGradient (G g) x‖ + ‖classicalGradient (G h) x‖
  let K := closedBall (0:Space) (3/2)
  have hc : Continuous W := by
    exact (Sobolev.classicalGradient_continuous (D.data.physical.inverse.smooth.of_le (by simp))).norm.add
      (Sobolev.classicalGradient_continuous (D.data.background.inverse.smooth.of_le (by simp))).norm
  have hd : eLpNorm (K.indicator fun _ => d g h) 3 volume ≤ 4 * δ g h := by
    rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num),
      ← ofReal_norm,Real.norm_of_nonneg (d_nonneg _ _),D.size,ENNReal.toReal_ofNat,mul_comm]
    exact mul_le_mul_left cube_bound _
  refine (eLpNorm_add_le hc.aestronglyMeasurable
    (measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable
    (by norm_num : (1:ℝ≥0∞) ≤ 3)).trans ?_
  exact (add_le_add D.first_lp hd).trans_eq (by ring)

end Input
end Curvature.Initial.PhysicalVelocity
