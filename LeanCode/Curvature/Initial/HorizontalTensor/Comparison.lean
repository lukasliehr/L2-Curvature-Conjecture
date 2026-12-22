import Curvature.Initial.HorizontalTensor.Pointwise

/-!
# Comparing classical and covariant gradients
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

variable {u : ComplexField r t}

def field (g : Field) (F : Phase) (w : Sphere) (s : ℝ) (u : ComplexField r t) (y : Plane) :=
  tensorSize g u (F.X w (s,y))

def columns (g : Field) (F : Phase) (w : Sphere) (s : ℝ) (u : ComplexField r t) (y : Plane) :=
  columnSize g (derivativeColumns F g w u) (F.X w (s,y))

def residual (g : Field) (F : Phase) (w : Sphere) (s : ℝ) (u : ComplexField r t) (y : Plane) :=
  symbols g F w s y * field g F w s u y

def gradient (F : Phase) (w : Sphere) (s : ℝ) (u : ComplexField r t) (I : Slot r t) (y : Plane) :=
  classicalGradient (pull F w s (u I)) y

def gradientSum (F : Phase) (w : Sphere) (s : ℝ) (u : ComplexField r t) (y : Plane) :=
  ∑ I, ‖gradient F w s u I y‖

theorem residual_nonneg (g F w s) (u : ComplexField r t) (y : Plane) :
    0 ≤ residual g F w s u y := mul_nonneg (sym_nonneg ..) (tensor_nonneg ..)

include h

theorem gradient_le (hu : SmoothRow F w s u) (I : Slot r t) (y : Plane) :
    ‖gradient F w s u I y‖ ≤ 8 * slotCost r t * (columns g F w s u y + residual g F w s u y) := by
  let G := gradient F w s u I y
  have hh : ‖G‖ ≤ ∑ j, ‖G j‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Sobolev.gradient_norm_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  exact hh.trans ((Finset.sum_le_sum fun i _ => partial_le h hu y i I).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        unfold columns residual field
        push_cast
        ring))

theorem column_entry (hu : SmoothRow F w s u) (j : Fin 2) (I : Slot r t) (y : Plane) :
    ‖derivativeColumns F g w u j I (F.X w (s,y))‖ ≤
      2 * ‖gradient F w s u I y‖ + 2 * slotCost r t * residual g F w s u y := by
  let V := frameCoord g F w s y j
  have hd : ‖V‖ ≤ 2 := frame_coord_norm h y j
  change ‖directional F g w u (F.X w (s,y)) I (F.leafFrame g w (F.X w (s,y)) j)‖ ≤ _
  rw [frame_apply h,slot_formula hu h.time]
  refine (norm_add_le ..).trans (add_le_add ?_ ((connection_error h u y V I).trans ?_))
  · let A := fderiv ℝ (pull F w s (u I)) y
    have he : A V = ∑ i, V i • A (axis i) := by
      conv_lhs => rw [← Sobolev.sum_coord_axis V]
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    change ‖A V‖ ≤ _
    rw [he]
    refine (norm_sum_le ..).trans ?_
    simp only [norm_smul]
    have hh := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖V i‖) (fun i => ‖A (axis i)‖)
    refine hh.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by norm_num))
    · rw [← PiLp.norm_sq_eq_of_L2,Real.sqrt_sq (norm_nonneg _)]
      exact hd
    conv_rhs => rw [← Real.sqrt_sq (norm_nonneg (gradient F w s u I y))]
    rw [Sobolev.gradient_norm_sq]
    exact le_rfl
  · change slotCost r t * ‖V‖ * residual g F w s u y ≤ _
    rw [mul_comm (slotCost r t)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (slotCost_pos _ _).le)
      (residual_nonneg ..)

theorem column_single (hu : SmoothRow F w s u) (j : Fin 2) (y : Plane) :
    tensorSize g (derivativeColumns F g w u j) (F.X w (s,y)) ≤
      2 * Norms.cost r t * (2 * gradientSum F w s u y +
        Norms.count r t * (2 * slotCost r t * residual g F w s u y)) := by
  refine (tensorSize_le h _ _).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by norm_num) (Norms.cost_nonneg _ _)))
  refine (Finset.sum_le_sum fun I _ => column_entry h hu j I y).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

theorem columns_le (hu : SmoothRow F w s u) (y : Plane) :
    columns g F w s u y ≤ 4 * Norms.cost r t *
      (2 * gradientSum F w s u y + Norms.count r t * (2 * slotCost r t * residual g F w s u y)) := by
  refine (column_sum ..).trans ((Finset.sum_le_sum fun j _ => column_single h hu j y).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end Curvature.Initial.HorizontalTensor
