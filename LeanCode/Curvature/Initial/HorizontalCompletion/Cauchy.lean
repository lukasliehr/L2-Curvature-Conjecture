import Curvature.Initial.HorizontalCompletion.Recovery

/-!
# Compact test sequences in the covariant graph norm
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

open HorizontalTensor (smooth_measurable)
open HorizontalCalculus.Component (total)
open HorizontalDifferential (smooth_sub measurable)
open HorizontalDensity (test_finite)

variable {u : ComplexField r t} {D : Columns r t} {v : ℕ → ComplexField r t}

theorem smooth (hu : TestRow F w s u) : SmoothRow F w s u := fun i => (hu i).1

include h

theorem finite_lp (hu : TestRow F w s u) : lpRow F g w s 2 u < ⊤ :=
  (lp_upper h (smooth_measurable h.time (smooth hu)) zero_le_one).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (test_finite h hu))

theorem finite_column (hu : TestRow F w s u) :
    columnNorm F g w s (derivativeColumns F g w u) < ⊤ :=
  (HorizontalTensor.derivative h (smooth hu) (test_finite h hu)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (test_finite h hu))

theorem derivative_cauchy (hv : ∀ n, TestRow F w s (v n))
    (ht : Tendsto (fun n : ℕ × ℕ => hRow F w s 1 (v n.1-v n.2)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ × ℕ =>
      columnNorm F g w s (derivativeColumns F g w (v n.1) - derivativeColumns F g w (v n.2)))
      atTop (𝓝 0) := by
  refine squeeze (times_zero (cost C r t) ht) fun n => ?_
  have h₁ := smooth (hv n.1)
  have h₂ := smooth (hv n.2)
  rw [derivative_sub h h₁ h₂]
  exact HorizontalTensor.derivative h (smooth_sub h h₁ h₂)
    (sub_fin (test_finite h (hv n.1)) (test_finite h (hv n.2)))

theorem first_pair (hu : TestRow F w s u) {a : ComplexField r t} (ha : TestRow F w s a) :
    hRow F w s 1 (u-a) ≤ ENNReal.ofReal (cost C r t) *
      (lpRow F g w s 2 (u-a) +
        columnNorm F g w s (derivativeColumns F g w u - derivativeColumns F g w a)) := by
  have h₁ := smooth hu
  have h₂ := smooth ha
  have hf := (lp_sub h (smooth_measurable h.time h₁) (smooth_measurable h.time h₂)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨finite_lp h hu,finite_lp h ha⟩)
  have hd := (col_sub h (measurable h h₁) (measurable h h₂)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨finite_column h hu,finite_column h ha⟩)
  rw [derivative_sub h h₁ h₂] at hd ⊢
  exact HorizontalTensor.first h (smooth_sub h h₁ h₂) hf hd

theorem graph_cauchy (hu : MeasurableRow F w s u) (hd : Meas F w s D)
    (hv : ∀ n, TestRow F w s (v n))
    (h₁ : Tendsto (fun n => lpRow F g w s 2 (v n-u)) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => columnNorm F g w s (derivativeColumns F g w (v n)-D)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ × ℕ => hRow F w s 1 (v n.1-v n.2)) atTop (𝓝 0) := by
  have hc := (paired h₁).add (paired h₂)
  rw [zero_add] at hc
  refine squeeze (times_zero (cost C r t) hc) fun n => ?_
  have h₃ := smooth (hv n.1)
  have h₄ := smooth (hv n.2)
  have hm := lp_sub h (measurable_sub (smooth_measurable h.time h₃) hu)
    (measurable_sub (smooth_measurable h.time h₄) hu)
  have ha := col_sub h (meas_sub (measurable h h₃) hd) (meas_sub (measurable h h₄) hd)
  rw [sub_sub_sub_cancel_right] at hm ha
  exact (first_pair h (hv n.1) (hv n.2)).trans (mul_le_mul_right (add_le_add hm ha) _)

end Curvature.Initial.HorizontalCompletion
