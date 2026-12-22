import Curvature.Initial.HorizontalTensor.Cost
import Curvature.Initial.HorizontalTensor.Residual

/-!
# Covariant derivative bound in terms of the first Sobolev norm

Use the L⁴ embedding and the uniform L⁴ bound of the connection,
with the coefficient comparisons valid on the selected leaf.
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

open HorizontalCalculus.Component (h_le fourthCost)
open HorizontalCalculus (to_area)
open Norms (count)

variable {u : ComplexField r t}

include h

theorem fourth (hu : SmoothRow F w s u) (hf : hRow F w s 1 u < ⊤) :
    lpRow F g w s 4 u ≤ ENNReal.ofReal (fourthCost r t) * hRow F w s 1 u := by
  obtain ⟨i,hi⟩ := HorizontalCalculus.Component.upper h u (smooth_measurable h.time hu)
    (by norm_num : (1:ℝ≥0∞) ≤ 4)
  have he := (Norms.lower_le (by norm_num : (1:ℝ)/2 ≤ 1) _).trans (h_le u F w s 1 i)
  have hb := (HorizontalCalculus.fourth_bound (he.trans_lt hf)).trans (mul_le_mul_right he _)
  rw [fourthCost,ENNReal.ofReal_mul (HorizontalCalculus.Component.total_pos _ _).le,mul_assoc]
  exact hi.trans (mul_le_mul_right hb _)

theorem residual_h1 (hu : SmoothRow F w s u) (hf : hRow F w s 1 u < ⊤) :
    eLpNorm (residual g F w s u) 2 volume ≤
      ENNReal.ofReal (4*C*fourthCost r t) * hRow F w s 1 u := by
  have hc := zero_lt_one.trans_le h.one
  refine (residual_four h hu).trans ((mul_le_mul_right
    (mul_le_mul_right (fourth h hu hf) _) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_ofNat]
  ring

theorem columns_l2 (hu : SmoothRow F w s u) :
    eLpNorm (columns g F w s u) 2 volume ≤ ENNReal.ofReal (4 * Norms.cost r t) *
      (2 * eLpNorm (gradientSum F w s u) 2 volume +
       ENNReal.ofReal (count r t * (2 * slotCost r t)) *
        eLpNorm (residual g F w s u) 2 volume) := by
  let L := count r t * (2 * slotCost r t)
  have hL : 0 ≤ L := mul_nonneg (count_pos _ _).le (mul_pos (by norm_num) (slotCost_pos _ _)).le
  let a := (2:ℝ) • gradientSum F w s u
  let b := L • residual g F w s u
  have ha : AEStronglyMeasurable a volume := (sum_continuous h hu).aestronglyMeasurable.const_smul _
  have hb : AEStronglyMeasurable b volume := (residual_measurable h hu).const_smul _
  have he (y) : ‖columns g F w s u y‖ ≤ 4 * Norms.cost r t * ‖(a+b) y‖ := by
    rw [Real.norm_of_nonneg (show 0 ≤ columns g F w s u y from column_nonneg ..)]
    refine (columns_le h hu y).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by norm_num) (Norms.cost_nonneg r t)))
    simp only [a,b,L,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact le_abs_self _
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall he) _).trans
    (mul_le_mul_right ((eLpNorm_add_le ha hb (by norm_num)).trans_eq ?_) _)
  unfold a b
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg hL,
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]

theorem derivative (hu : SmoothRow F w s u) (hf : hRow F w s 1 u < ⊤) :
    columnNorm F g w s (derivativeColumns F g w u) ≤
      ENNReal.ofReal (cost C r t) * hRow F w s 1 u := by
  have he := (to_area h (by norm_num : (1:ℝ≥0∞) ≤ 2) (columns g F w s u)).trans
    (mul_le_mul_right ((columns_l2 h hu).trans
      (mul_le_mul_right (add_le_add (mul_le_mul_right (sum_gradient h hu hf) _)
        (mul_le_mul_right (residual_h1 h hu hf) _)) _)) _)
  refine he.trans (le_trans ?_
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (derivative_cost C r t)) _))
  have hl := Norms.cost_nonneg r t
  have hn := count_pos r t
  have hs := slotCost_pos r t
  have hc := zero_lt_one.trans_le h.one
  have hf' := fourthCost_pos r t
  rw [derivativeCost,ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * Norms.cost r t),
    ENNReal.ofReal_add (by norm_num) (by positivity)]
  simp only [ENNReal.ofReal_mul (show 0 ≤ (2:ℝ) by norm_num),
    ENNReal.ofReal_mul (show 0 ≤ (4:ℝ) by norm_num),
    ENNReal.ofReal_mul (show 0 ≤ (16:ℝ) by norm_num),
    ENNReal.ofReal_mul (show 0 ≤ count r t from hn.le),
    ENNReal.ofReal_mul (show 0 ≤ 2 * slotCost r t by positivity),ENNReal.ofReal_ofNat]
  apply le_of_eq
  ring

end Curvature.Initial.HorizontalTensor
