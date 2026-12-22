import Curvature.Initial.HorizontalCompletion.Order

/-!
# Identifying the Sobolev limit with the prescribed measurable field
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

open HorizontalCalculus.Component (h_le total)
open Sobolev (Hs)

variable {u : ComplexField r t} {v : ℕ → ComplexField r t}

theorem tends_of_size {b : ℝ} {a : ℕ → Row (Slot r t) b} {z : Row (Slot r t) b}
    (hu : RepresentsC F w s u z) (ha : ∀ n, RepresentsC F w s (v n) (a n))
    (ht : Tendsto (fun n => hRow F w s b (v n-u)) atTop (𝓝 0)) (i : Slot r t) :
    Tendsto (fun n => a n i) atTop (𝓝 (z i)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he : Tendsto (fun n => ‖a n i-z i‖ₑ) atTop (𝓝 0) := by
    refine squeeze ht fun n => ?_
    rw [← (BranchEnergy.rep_sub (ha n i) (hu i)).size_eq]
    exact h_le _ _ _ _ _ _
  simpa only [Function.comp_def,toReal_enorm,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

include h

theorem recover (hm : MeasurableRow F w s u) (hf : lpRow F g w s 2 u < ⊤)
    (hv : ∀ n, MeasurableRow F w s (v n)) (ha : ∀ n, hRow F w s 1 (v n) < ⊤)
    (ht : Tendsto (fun n => lpRow F g w s 2 (v n-u)) atTop (𝓝 0))
    (hc : Tendsto (fun n : ℕ × ℕ => hRow F w s 1 (v n.1-v n.2)) atTop (𝓝 0)) :
    Tendsto (fun n => hRow F w s 1 (v n)) atTop (𝓝 (hRow F w s 1 u)) := by
  obtain ⟨z,a,har,hz⟩ := complete ha hc
  obtain ⟨x,hx⟩ := classes (row_finite h hm hf)
  have he : RepresentsC F w s u z := by
    let B : Horizontal 1 →L[ℂ] Horizontal 0 := Hs.lower zero_le_one
    have hl := zero_limit h (fun n => measurable_sub (hv n) hm) ht
    have hw : ∀ n, RepresentsC F w s (v n) (fun i => B (a n i)) :=
      fun n i => (har n i).lower zero_le_one
    intro i
    have hlim := tends_of_size hx hw hl i
    have eq : B (z i) = x i :=
      tendsto_nhds_unique ((B.continuous.tendsto _).comp (hz i)) hlim
    apply PlanarMultipliers.represents zero_le_one
    have hh := Norms.physical (hx i)
    rw [← eq] at hh
    exact hh
  rw [Leaf.hRow_eq F w s he]
  exact limit_row har hz

theorem lp_complete (hv : ∀ n, MeasurableRow F w s (v n))
    (hf : ∀ n, lpRow F g w s 2 (v n) < ⊤)
    (ht : Tendsto (fun n : ℕ × ℕ => lpRow F g w s 2 (v n.1-v n.2)) atTop (𝓝 0)) :
    ∃ a : ComplexField r t, MeasurableRow F w s a ∧ lpRow F g w s 2 a < ⊤ ∧
      Tendsto (fun n => lpRow F g w s 2 (v n-a)) atTop (𝓝 0) := by
  have hc := zero_limit h (fun n : ℕ × ℕ => measurable_sub (hv n.1) (hv n.2)) ht
  obtain ⟨z,a,ha,hz⟩ := complete (fun n => row_finite h (hv n) (hf n)) hc
  obtain ⟨u,hu,hr⟩ := realize (z := z) le_rfl F w s
  refine ⟨u,hu,(lp_upper h hu (le_refl 0)).trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top ?_),?_⟩
  · rw [Leaf.hRow_eq F w s hr]
    exact Leaf.rowSize_finite z
  exact squeeze (times_zero (total r t) (limit_sub hr ha hz))
    fun n => lp_upper h (measurable_sub (hv n) hu) le_rfl

end Curvature.Initial.HorizontalCompletion
