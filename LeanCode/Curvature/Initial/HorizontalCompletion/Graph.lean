import Curvature.Initial.HorizontalCompletion.Triangle
import Curvature.Initial.HorizontalCompletion.Measurable
import Curvature.Initial.HorizontalDifferential

/-!
# Additive estimates in the two terms of the graph norm
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCompletion
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open ForcedStrip
open ForcedStrip.Norms (Horizontal size)
open ForcedStrip.Leaf (Row RepresentsC ComplexField Columns part combined pull tensorSize lpRow
  SmoothRow MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow Completed)
open HorizontalCalculus (LeafData)
open HorizontalTensor (tensor_nonneg column_nonneg cost)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

variable {u v : ComplexField r t} {a b : Columns r t}

private theorem plus {μ : Measure Plane} {a b c : Plane → ℝ}
    (hb : AEStronglyMeasurable b μ) (hc : AEStronglyMeasurable c μ)
    (ha : ∀ y, 0 ≤ a y) (hle : ∀ y, a y ≤ b y + c y) :
    eLpNorm a 2 μ ≤ eLpNorm b 2 μ + eLpNorm c 2 μ := by
  have hsum := eLpNorm_add_le hb hc (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine le_trans ?_ hsum
  apply eLpNorm_mono
  intro y
  rw [Pi.add_apply,Real.norm_of_nonneg (ha y)]
  exact (hle y).trans (le_abs_self _)

include h

theorem derivative_sub (hu : SmoothRow F w s u) (hv : SmoothRow F w s v) :
    columnNorm F g w s (derivativeColumns F g w u - derivativeColumns F g w v) =
      columnNorm F g w s (derivativeColumns F g w (u-v)) := by
  apply eLpNorm_congr_ae
  refine Eventually.of_forall fun y => ?_
  change columnSize g _ (F.X w (s,y)) = columnSize g _ (F.X w (s,y))
  simp only [columnSize, tensorSize, combined, Norms.magnitude, part,
    HorizontalDifferential.sub h hu hv y]


theorem lp_add (hu : MeasurableRow F w s u) (hv : MeasurableRow F w s v) :
    lpRow F g w s 2 (u+v) ≤ lpRow F g w s 2 u + lpRow F g w s 2 v := by
  exact plus (lengths h hu) (lengths h hv) (fun _ => tensor_nonneg ..)
    (fun _ => tensor_triangle ..)

theorem col_add (ha : Meas F w s a) (hb : Meas F w s b) :
    columnNorm F g w s (a+b) ≤ columnNorm F g w s a + columnNorm F g w s b := by
  exact plus (column_lengths h ha) (column_lengths h hb) (fun _ => column_nonneg ..)
    (fun _ => column_triangle ..)

theorem lp_sub (hu : MeasurableRow F w s u) (hv : MeasurableRow F w s v) :
    lpRow F g w s 2 (u-v) ≤ lpRow F g w s 2 u + lpRow F g w s 2 v := by
  have he : tensorSize g (-v) = tensorSize g v := funext (tensor_neg g v)
  rw [sub_eq_add_neg]
  refine (lp_add h hu (v := -v) (fun i => (hv i).neg)).trans_eq ?_
  simp only [lpRow,he]

theorem col_sub (ha : Meas F w s a) (hb : Meas F w s b) :
    columnNorm F g w s (a-b) ≤ columnNorm F g w s a + columnNorm F g w s b := by
  have he : columnSize g (-b) = columnSize g b := funext (column_neg g b)
  rw [sub_eq_add_neg]
  refine (col_add h ha (b := -b) (fun i j => (hb i j).neg)).trans_eq ?_
  simp only [columnNorm,he]

theorem lp_le (hu : MeasurableRow F w s u) (hv : MeasurableRow F w s v) :
    lpRow F g w s 2 u ≤ lpRow F g w s 2 (u-v) + lpRow F g w s 2 v := by
  simpa only [sub_add_cancel] using lp_add h (measurable_sub hu hv) hv

theorem col_le (ha : Meas F w s a) (hb : Meas F w s b) :
    columnNorm F g w s a ≤ columnNorm F g w s (a-b) + columnNorm F g w s b := by
  simpa only [sub_add_cancel] using col_add h (meas_sub ha hb) hb

theorem col_rev (ha : Meas F w s a) (hb : Meas F w s b) :
    columnNorm F g w s b ≤ columnNorm F g w s a + columnNorm F g w s (a-b) := by
  simpa only [sub_sub_cancel] using col_sub h ha (meas_sub ha hb)

end Curvature.Initial.HorizontalCompletion
