import Curvature.Initial.ForcedStrip.FirstNormal.Derivative

/-!
# Constants for the strong source bound

For `st:initial-angular:r-forcing`, retain one factor of the
smallness parameter in each product. The constants for J, P and
the lapse Laplacian are fixed before the angular datum.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing.First
open FirstNormal (derivativeCost derivativeCost_pos)

def productCost (CL : ℝ) := 701 * CL + 1536 * CL^3 + 2 * CL * derivativeCost CL

def constant (CL : ℝ) := 4 * (243 * CL + productCost CL)

variable {CL ε : ℝ}

theorem productCost_pos (hc : 1 ≤ CL) : 0 < productCost CL := by
  have hh := zero_lt_one.trans_le hc
  have hd := derivativeCost_pos CL hc
  unfold productCost
  positivity

theorem constant_pos (hc : 1 ≤ CL) : 0 < constant CL := by
  have hh := zero_lt_one.trans_le hc
  have hp := productCost_pos hc
  unfold constant
  positivity

private theorem combine (L R e M Z Y : ℝ≥0∞) (hs : L*e ≤ 1) :
    let A := L*e
    let B := M+Z+Y
    M * (29*A + 10*(8*A*(8*A)) + 4*(A*(8*A))) +
      6 * (8*(L^2*Y)*(8*A)) + 18 * (8*A*(8*(L^2*Y))) + 2 * (A * (R*B)) ≤
      (701*L + 1536*L^3 + 2*L*R) * e * B := by
  intro A B
  have hh : 29*A + 10*(8*A*(8*A)) + 4*(A*(8*A)) ≤ 701*A := by
    have hu : 8*A ≤ 8 := mul_le_of_le_one_right zero_le hs
    exact (add_le_add (add_le_add_right (mul_le_mul_right (mul_le_mul_left hu _) _) _)
      (mul_le_mul_right (mul_le_mul_left hs _) _)).trans_eq (by unfold A; ring)
  have hm : M ≤ B := le_self_add.trans le_self_add
  have hy : Y ≤ B := le_add_self
  calc
    _ ≤ B * (701*A) + 6 * (8*(L^2*B)*(8*A)) +
        18 * (8*A*(8*(L^2*B))) + 2 * (A*(R*B)) := by gcongr
    _ = _ := by unfold A; ring

theorem product_cost (hc : 1 ≤ CL) (hs : CL*ε ≤ 1/2) (M Z Y : ℝ≥0∞) :
    let A := ENNReal.ofReal (CL*ε)
    let L := ENNReal.ofReal CL
    let B := M+Z+Y
    M * (29*A + 10*(8*A*(8*A)) + 4*(A*(8*A))) +
      6 * (8*(L^2*Y)*(8*A)) + 18 * (8*A*(8*(L^2*Y))) +
      2 * (A * (ENNReal.ofReal (derivativeCost CL)*B)) ≤
      ENNReal.ofReal (productCost CL) * ENNReal.ofReal ε * B := by
  have hL := zero_lt_one.trans_le hc
  have hR := derivativeCost_pos CL hc
  have hh : ENNReal.ofReal (CL*ε) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  dsimp only
  rw [ENNReal.ofReal_mul hL.le] at hh ⊢
  refine (combine _ _ _ _ _ _ hh).trans_eq ?_
  rw [productCost,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (show 0 ≤ 2*CL by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 701),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1536),ENNReal.ofReal_pow hL.le]
  simp only [ENNReal.ofReal_ofNat]

end Curvature.Initial.ForcedStrip.Forcing.First
