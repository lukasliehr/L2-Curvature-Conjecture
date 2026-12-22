import Curvature.Initial.HorizontalCompletion.Columns
import Curvature.Initial.HorizontalCompletion.Cauchy

/-!
# The completed first-order graph in (P3)(vii) of `st:fd062-2:products`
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
open HorizontalDifferential (measurable)
open HorizontalDensity (test_finite)

variable {u : ComplexField r t} {D : Columns r t}

include h

theorem extend (u : ComplexField r t) (hm : MeasurableRow F w s u) (hf : hRow F w s 1 u < ⊤) :
    ∃ D, Completed F g w s u D := by
  obtain ⟨v,hv,ha,ht⟩ := HorizontalDensity.density h u hm hf
  have hc := derivative_cauchy h hv (h_cauchy hf ha ht)
  obtain ⟨D,hd,hf',hl⟩ := column_complete h
    (v := fun n => derivativeColumns F g w (v n))
    (fun n => measurable h (smooth (hv n))) (fun n => finite_column h (hv n)) hc
  refine ⟨D,hm,hd,(lp_upper h hm zero_le_one).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf),hf',v,hv,?_,hl⟩
  exact squeeze (times_zero (total r t) ht) fun n =>
    lp_upper h (measurable_sub (smooth_measurable h.time (smooth (hv n))) hm) zero_le_one

theorem first (hu : Completed F g w s u D) (_hm : lpRow F g w s 2 u < ⊤)
    (_hd : columnNorm F g w s D < ⊤) :
    hRow F w s 1 u ≤ ENNReal.ofReal (cost C r t) *
      (lpRow F g w s 2 u + columnNorm F g w s D) := by
  obtain ⟨hm,hd,hf,_,v,hv,h₁,h₂⟩ := hu
  have h₃ := recover h hm hf (fun n => smooth_measurable h.time (smooth (hv n)))
    (fun n => test_finite h (hv n)) h₁ (graph_cauchy h hm hd hv h₁ h₂)
  have hc := (h₁.add (tendsto_const_nhds (x := lpRow F g w s 2 u))).add
    (h₂.add (tendsto_const_nhds (x := columnNorm F g w s D)))
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (cost C r t)) hc
    (Or.inr ENNReal.ofReal_ne_top)
  rw [zero_add,zero_add] at ht
  refine le_of_tendsto_of_tendsto h₃ ht (.of_forall fun n => ?_)
  have ha := smooth (hv n)
  exact (HorizontalTensor.first h ha (finite_lp h (hv n)) (finite_column h (hv n))).trans
    (mul_le_mul_right (add_le_add (lp_le h (smooth_measurable h.time ha) hm)
      (col_le h (measurable h ha) hd)) _)

theorem derivative (hu : Completed F g w s u D) (_hf : hRow F w s 1 u < ⊤) :
    columnNorm F g w s D ≤ ENNReal.ofReal (cost C r t) * hRow F w s 1 u := by
  obtain ⟨hm,hd,hl,_,v,hv,h₁,h₂⟩ := hu
  have h₃ := recover h hm hl (fun n => smooth_measurable h.time (smooth (hv n)))
    (fun n => test_finite h (hv n)) h₁ (graph_cauchy h hm hd hv h₁ h₂)
  have ht := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (cost C r t)) h₃
    (Or.inr ENNReal.ofReal_ne_top)).add h₂
  rw [add_zero] at ht
  refine ge_of_tendsto ht (.of_forall fun n => ?_)
  have ha := smooth (hv n)
  exact (col_rev h (measurable h ha) hd).trans
    (add_le_add (HorizontalTensor.derivative h ha (test_finite h (hv n))) le_rfl)

end Curvature.Initial.HorizontalCompletion
