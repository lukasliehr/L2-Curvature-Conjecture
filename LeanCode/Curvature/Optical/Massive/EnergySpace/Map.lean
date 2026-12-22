import Curvature.Optical.Massive.Arrays.Time.Commute
import Curvature.Optical.Massive.EnergySpace.Post
import Curvature.Sharp.SquareSum

/-!
# A uniform component map estimate

For `st:fm110-2:energy-space`, commute the constant real map with
the common Fourier projections to control the initial half-order
term. The factor 20 is independent of both component dimensions.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab Cutoff RealEnergy realProject scale)
open Sharp.Euclidean (realSize)
open Sobolev (L2Class Hs Gradient)

variable {s t : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (C : Cutoff) (D : V →L[ℝ] W)

def sum (v : L2Class 2 V) :=
  ∑' j, ENNReal.ofReal (scale j ^ (2*((1:ℝ)/2))) * ‖realProject C j v‖ₑ ^ 2

theorem upper (v : L2Class 2 V) : sum C v ≤ 14 * realSize (1/2) v ^ 2 := by
  refine (Sharp.realProject_square_sum C (1/2) v).2.trans_eq ?_
  have h : ENNReal.ofReal ((14:ℝ) ^ (2 * |(1:ℝ)/2|)) = 14 := by norm_num
  rw [h]
  rfl

theorem lower (v : L2Class 2 V) : realSize (1/2) v ^ 2 ≤ 28 * sum C v := by
  refine le_trans ?_ (mul_le_mul_right (Sharp.realProject_square_sum C (1/2) v).1 28)
  rw [← mul_assoc,show 28 * ENNReal.ofReal ((1:ℝ)/2 * (14:ℝ)^(-2*|(1:ℝ)/2|)) = 1 by
    rw [show (-2*|(1:ℝ)/2|) = -1 by norm_num,Real.rpow_neg_one,
      ← ENNReal.ofReal_ofNat (n := 28),← ENNReal.ofReal_mul (by norm_num)]
    norm_num,one_mul]
  exact le_rfl

theorem sum_post (v : L2Class 2 V) :
    sum C (D.compLpL 2 volume v) ≤ ENNReal.ofReal ‖D‖ ^ 2 * sum C v := by
  rw [sum,sum,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hh := ENNReal.ofReal_le_ofReal (Arrays.project_map_norm C D i v)
  rw [ENNReal.ofReal_mul (norm_nonneg _)] at hh
  rw [mul_left_comm (ENNReal.ofReal ‖D‖ ^ 2),← ofReal_norm,← ofReal_norm]
  exact mul_le_mul_right ((pow_le_pow_left' hh 2).trans_eq (mul_pow _ _ 2)) _

include C in
theorem map_half (v : L2Class 2 V) :
    realSize (1/2) (D.compLpL 2 volume v) ≤ 20 * ENNReal.ofReal ‖D‖ * realSize (1/2) v := by
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two]
  refine (lower C _).trans ((mul_le_mul_right
    ((sum_post C D v).trans (mul_le_mul_right (upper C v) _)) _).trans ?_)
  calc
    _ = (28*14) * (ENNReal.ofReal ‖D‖ ^ 2 * realSize (1/2) v ^ 2) := by ac_rfl
    _ ≤ (20:ℝ≥0∞)^2 * (ENNReal.ofReal ‖D‖ ^ 2 * realSize (1/2) v ^ 2) :=
      mul_le_mul_left (by norm_num) _
    _ = _ := by rw [mul_pow,mul_pow, mul_assoc]

include C in
theorem map_size (u : RealEnergy s V) :
    (post D u).size ≤ 20 * ENNReal.ofReal ‖D‖ * u.size := by
  rw [Sharp.RealEnergy.size,Sharp.RealEnergy.size,post_value D u (left_mem_Icc.mpr u.pos.le),
    mul_add]
  exact add_le_add ((post_bulk D u).trans (mul_le_mul_left
    (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0∞) ≤ 20)) _))
    (map_half C D _)

end Curvature.Optical.Massive.EnergySpace
