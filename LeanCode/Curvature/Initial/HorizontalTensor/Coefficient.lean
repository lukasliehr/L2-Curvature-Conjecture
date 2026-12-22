import Curvature.Initial.HorizontalTensor.Cost
import Curvature.Initial.HorizontalTensor.Residual

/-!
# The scalar multiplier inputs for each coefficient entry

The L² estimate here uses the uniform L² norm of the Christoffel
symbols. The bound never needs an L⁴ derivative of the coefficient.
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

open HorizontalCalculus.Component (length length_pos)
open HorizontalCalculus (smooth_pull)

private theorem domination {E : Type*} [NormedAddCommGroup E]
    {a b : Plane → ℝ} {f : Plane → E} {L : ℝ} (hc : 0 ≤ L)
    (hf : AEStronglyMeasurable f volume) (hb : AEStronglyMeasurable b volume)
    (ha : ∀ y, 0 ≤ a y) (he : ∀ y, ‖f y‖ ≤ L * (a y + b y)) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal L *
      (eLpNorm a 2 volume + eLpNorm b 2 volume) := by
  let v : Plane → ℝ := L • b
  let u := fun y => max (‖f y‖ - v y) 0
  have hv : AEStronglyMeasurable v volume := hb.const_smul _
  have hu : AEStronglyMeasurable u volume :=
    ((hf.norm.aemeasurable.sub hv.aemeasurable).max aemeasurable_const).aestronglyMeasurable
  have hh : eLpNorm f 2 volume ≤ eLpNorm (u+v) 2 volume := by
    refine eLpNorm_mono fun y => ?_
    rw [Pi.add_apply,Real.norm_eq_abs]
    exact (sub_le_iff_le_add.mp (le_max_left _ _)).trans (le_abs_self _)
  have he' : eLpNorm u 2 volume ≤ ENNReal.ofReal L * eLpNorm a 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) _
    rw [Real.norm_of_nonneg (show 0 ≤ u y from le_max_right _ _),Real.norm_of_nonneg (ha y)]
    refine max_le ?_ (mul_nonneg hc (ha y))
    rw [sub_le_iff_le_add]
    exact (he y).trans_eq (mul_add _ _ _)
  refine hh.trans ((eLpNorm_add_le hu hv (by norm_num)).trans ?_)
  rw [mul_add]
  exact add_le_add he' (by rw [show v = L • b from rfl,eLpNorm_const_smul,
    Real.enorm_of_nonneg hc])

variable {u : ComplexField r t}
include h

theorem gradient_bound (hu : SmoothRow F w s u) (i : Slot r t) :
    eLpNorm (gradient F w s u i) 2 volume ≤
      ENNReal.ofReal (gradCost r t) * (4 * columnNorm F g w s (derivativeColumns F g w u) +
        eLpNorm (residual g F w s u) 2 volume) :=
  (domination (gradCost_pos _ _).le (grad_continuous h hu i).aestronglyMeasurable
    (residual_measurable h hu) (a := columns g F w s u) (fun _ => column_nonneg ..)
    (gradient_le h hu i)).trans (mul_le_mul_right (add_le_add (columns_bound h u) le_rfl) _)

theorem coefficient (hu : SmoothRow F w s u) (_hf : Leaf.coefficient g F w s u < ⊤)
    (i : Slot r t) :
    eLpNorm (pull F w s (u i)) ⊤ volume +
        eLpNorm (classicalGradient (pull F w s (u i))) 2 volume ≤
      ENNReal.ofReal (cost C r t) * Leaf.coefficient g F w s u := by
  have hv := HorizontalCalculus.Component.le h u (p := ⊤) le_top i
  have hd := (gradient_bound h hu i).trans (mul_le_mul_right
    (add_le_add le_rfl (residual_sup h u)) _)
  have he₁ : lpRow F g w s ⊤ u ≤ Leaf.coefficient g F w s u := le_self_add
  have he₂ : columnNorm F g w s (derivativeColumns F g w u) ≤ Leaf.coefficient g F w s u := by
    rw [coefficient_eq]
    exact le_add_self
  refine (add_le_add (hv.trans (mul_le_mul_right he₁ _)) hd).trans ?_
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (coefficient_cost C r t)) _)
  have hn := zero_le_one.trans h.one
  have hg := gradCost_pos r t
  rw [coefficientCost,ENNReal.ofReal_add (length_pos _ _).le (by positivity),
    ENNReal.ofReal_mul hg.le,ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,add_mul,mul_assoc,
    add_mul,mul_comm (4:ℝ≥0∞) (ENNReal.ofReal C),mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_right (add_le_add (mul_le_mul_right he₂ _)
    (mul_le_mul_right (mul_le_mul_right he₁ _) _)) _)

end Curvature.Initial.HorizontalTensor
