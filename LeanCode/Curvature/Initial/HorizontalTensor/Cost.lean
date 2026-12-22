import Curvature.Initial.HorizontalTensor.Pointwise
import Curvature.Initial.HorizontalCalculus.Embeddings

/-!
# Constants for a fixed pair of slot counts
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open ForcedStrip
open ForcedStrip (Phase Types Slot AmbientTensor)
open ForcedStrip.Norms (Horizontal Represents size leafLp)
open ForcedStrip.Leaf (ComplexField Columns part combined pull tensorSize lpRow SmoothRow
  MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow FirstOrderGraph Completed)
open HorizontalCalculus (LeafData symbols)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

open HorizontalCalculus.Component (length total length_pos total_pos fourthCost interpolationCost)
open Norms (count)

def gradCost (r t : ℕ) := 8 * slotCost r t
def coefficientCost (C : ℝ) (r t : ℕ) := length r t + gradCost r t * (4 + 4*C)
def derivativeCost (C : ℝ) (r t : ℕ) :=
  16 * Norms.cost r t * (2 + count r t * (2 * slotCost r t * (4*C*fourthCost r t)))
def valueCost (r t : ℕ) := count r t * (length r t + gradCost r t * 4)
def productCost (C : ℝ) (r t : ℕ) := count r t * (gradCost r t * (4*C))
def firstCost (C : ℝ) (r t : ℕ) :=
  2 * valueCost r t + productCost C r t ^ 2 * √(interpolationCost r t)
def cost (C : ℝ) (r t : ℕ) :=
  max 1 (max (coefficientCost C r t) (max (derivativeCost C r t) (firstCost C r t)))

theorem cost_one (C : ℝ) (r t : ℕ) : 1 ≤ cost C r t := le_max_left ..
theorem gradCost_pos (r t : ℕ) : 0 < gradCost r t :=
  mul_pos (by norm_num) (slotCost_pos _ _)

theorem count_pos (r t : ℕ) : 0 < count r t := zero_lt_one.trans_le (count_one _ _)

theorem coefficient_cost (C : ℝ) (r t : ℕ) : coefficientCost C r t ≤ cost C r t :=
  (le_max_left ..).trans (le_max_right ..)

theorem derivative_cost (C : ℝ) (r t : ℕ) : derivativeCost C r t ≤ cost C r t :=
  ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)

theorem first_cost (C : ℝ) (r t : ℕ) : firstCost C r t ≤ cost C r t :=
  ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)

theorem fourthCost_pos (r t : ℕ) : 0 < fourthCost r t :=
  mul_pos (total_pos _ _) PlanarMultipliers.four_pos

theorem interpolationCost_pos (r t : ℕ) : 0 < interpolationCost r t :=
  mul_pos (mul_pos (pow_pos (total_pos _ _) _) (zero_lt_one.trans_le HorizontalCalculus.C₄_one))
    (pow_pos (length_pos _ _) _)

theorem valueCost_pos (r t : ℕ) : 0 < valueCost r t :=
  mul_pos (count_pos _ _) (add_pos (length_pos _ _) (mul_pos (gradCost_pos _ _) (by norm_num)))

theorem productCost_pos (hC : 1 ≤ C) (r t : ℕ) : 0 < productCost C r t :=
  mul_pos (count_pos _ _) (mul_pos (gradCost_pos _ _) (mul_pos (by norm_num)
    (zero_lt_one.trans_le hC)))

end Curvature.Initial.HorizontalTensor
