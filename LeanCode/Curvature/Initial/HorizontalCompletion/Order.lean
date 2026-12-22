import Curvature.Initial.HorizontalCompletion.Limits
import Curvature.Initial.HorizontalCompletion.Graph

/-!
# Recovering horizontal classes from convergence in the metric norm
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

open HorizontalCalculus.Component (h_le total length)
open PlanarMultipliers (physical represents)
open Sobolev (Hs)

variable {u : ComplexField r t} {v : ℕ → ComplexField r t} {b : ℝ}

theorem size_limit (hv : ∀ n, hRow F w s b (v n) < ⊤)
    (hu : hRow F w s b u < ⊤)
    (ht : Tendsto (fun n => hRow F w s b (v n-u)) atTop (𝓝 0)) :
    Tendsto (fun n => hRow F w s b (v n)) atTop (𝓝 (hRow F w s b u)) := by
  obtain ⟨z,hz⟩ := classes hu
  choose a ha using fun n => classes (hv n)
  rw [Leaf.hRow_eq F w s hz]
  refine limit_row ha fun i => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have he : Tendsto (fun n => ‖a n i-z i‖ₑ) atTop (𝓝 0) := by
    refine squeeze ht fun n => ?_
    rw [← (BranchEnergy.rep_sub (ha n i) (hz i)).size_eq]
    exact h_le _ _ _ _ _ _
  simpa only [Function.comp_def,toReal_enorm,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

theorem limit_sub {z : Row (Slot r t) b} {a : ℕ → Row (Slot r t) b}
    (hu : RepresentsC F w s u z)
    (ha : ∀ n, RepresentsC F w s (v n) (a n))
    (ht : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (z i))) :
    Tendsto (fun n => hRow F w s b (v n-u)) atTop (𝓝 0) := by
  have he (i) : Tendsto (fun n => Leaf.hSize F w s b ((v n-u) i)) atTop (𝓝 0) := by
    simp_rw [Leaf.hSize, fun n => (sub_class (ha n) hu i).size_eq,Pi.sub_apply,← ofReal_norm]
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp (ht i))
  simpa only [hRow,Finset.sum_const_zero] using!
    tendsto_finsetSum (a := fun _ => (0:ℝ≥0∞)) Finset.univ (fun i _ => he i)

theorem realize {z : Row (Slot r t) b} (hb : 0 ≤ b) (F : Phase) (w : Sphere) (s : ℝ) :
    ∃ u : ComplexField r t, MeasurableRow F w s u ∧ RepresentsC F w s u z := by
  let u : ComplexField r t := fun i x => Hs.physical hb (z i) (F.foot w x)
  have he (i) : pull F w s (u i) = ⇑(Hs.physical hb (z i)) := by
    funext y
    simp only [pull,u,F.foot_X]
  exact ⟨u,fun i => (he i).symm ▸ (Lp.memLp (Hs.physical hb (z i))).1,
    fun i => represents hb (EventuallyEq.of_eq (he i).symm)⟩

include h

theorem zero_lower (hm : MeasurableRow F w s u) (i : Slot r t) :
    Leaf.hSize F w s 0 (u i) ≤ ENNReal.ofReal (length r t) * lpRow F g w s 2 u := by
  rw [Leaf.hSize,Norms.size_zero (hm i)]
  exact HorizontalCalculus.Component.le h u (by norm_num) i

theorem row_finite (hm : MeasurableRow F w s u) (hf : lpRow F g w s 2 u < ⊤) :
    hRow F w s 0 u < ⊤ :=
  ENNReal.sum_lt_top.mpr fun i _ => (zero_lower h hm i).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

theorem lp_upper (hm : MeasurableRow F w s u) (hb : 0 ≤ b) :
    lpRow F g w s 2 u ≤ ENNReal.ofReal (total r t) * hRow F w s b u := by
  obtain ⟨i,hi⟩ := HorizontalCalculus.Component.upper h u hm (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [← Norms.size_zero (hm i)] at hi
  exact hi.trans (mul_le_mul_right ((Norms.lower_le hb _).trans (h_le u F w s b i)) _)

theorem zero_limit {ι : Type*} {l : Filter ι} {U : ι → ComplexField r t}
    (hm : ∀ i, MeasurableRow F w s (U i))
    (ht : Tendsto (fun i => lpRow F g w s 2 (U i)) l (𝓝 0)) :
    Tendsto (fun i => hRow F w s 0 (U i)) l (𝓝 0) := by
  have he (j) : Tendsto (fun i => Leaf.hSize F w s 0 (U i j)) l (𝓝 0) :=
    squeeze (times_zero (length r t) ht) fun i => zero_lower h (hm i) j
  simpa only [hRow,Finset.sum_const_zero] using!
    tendsto_finsetSum (a := fun _ => (0:ℝ≥0∞)) Finset.univ (fun i _ => he i)

end Curvature.Initial.HorizontalCompletion
