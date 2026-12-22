import Curvature.Initial.HorizontalDensity
import Curvature.Initial.HorizontalTensor

/-!
# Completeness in the horizontal norms, component by component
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

open HorizontalCalculus.Component (h_le)
open PlanarMultipliers (physical represents)
open Sobolev (Hs)

theorem squeeze {ι : Type*} {l : Filter ι} {a b : ι → ℝ≥0∞}
    (ht : Tendsto b l (𝓝 0)) (hle : ∀ i, a i ≤ b i) : Tendsto a l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hle

theorem times_zero {ι : Type*} {l : Filter ι} {a : ι → ℝ≥0∞}
    (A : ℝ) (ht : Tendsto a l (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal A * a n) l (𝓝 0) := by
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) ht
    (Or.inr ENNReal.ofReal_ne_top)

theorem paired {a : ℕ → ℝ≥0∞} (ht : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ × ℕ => a n.1 + a n.2) atTop (𝓝 0) := by
  have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  simpa only [Function.comp_def,zero_add] using (ht.comp h₁).add (ht.comp h₂)

variable {b : ℝ} {u : ComplexField r t} {v : ℕ → ComplexField r t}

theorem classes (hu : hRow F w s b u < ⊤) :
    ∃ z : Row (Slot r t) b, RepresentsC F w s u z := by
  choose z hz using fun i => Norms.finite_iff.mp ((h_le u F w s b i).trans_lt hu).ne
  exact ⟨z,hz⟩

theorem sub_class {u v : ComplexField r t} {a c : Row (Slot r t) b}
    (hu : RepresentsC F w s u a) (hv : RepresentsC F w s v c) :
    RepresentsC F w s (u-v) (a-c) := fun i => BranchEnergy.rep_sub (hu i) (hv i)

theorem sub_fin {u v : ComplexField r t} (hu : hRow F w s b u < ⊤)
    (hv : hRow F w s b v < ⊤) : hRow F w s b (u-v) < ⊤ := by
  obtain ⟨a,ha⟩ := classes hu
  obtain ⟨c,hc⟩ := classes hv
  rw [Leaf.hRow_eq F w s (sub_class ha hc)]
  exact Leaf.rowSize_finite _

theorem h_cauchy (hu : hRow F w s b u < ⊤) (hv : ∀ n, hRow F w s b (v n) < ⊤)
    (ht : Tendsto (fun n => hRow F w s b (v n-u)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ × ℕ => hRow F w s b (v n.1-v n.2)) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := classes hu
  choose c hc using fun n => classes (hv n)
  refine squeeze (paired ht) fun n => ?_
  rw [Leaf.hRow_eq F w s (sub_class (hc _) (hc _)),Leaf.hRow_eq F w s (sub_class (hc _) ha),
    Leaf.hRow_eq F w s (sub_class (hc _) ha),Leaf.rowSize,Leaf.rowSize,Leaf.rowSize,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply,← ofReal_norm,← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  rw [← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm (c n.2 i)]
  exact ENNReal.ofReal_le_ofReal (dist_triangle _ _ _)

theorem complete (hv : ∀ n, hRow F w s b (v n) < ⊤)
    (ht : Tendsto (fun n : ℕ × ℕ => hRow F w s b (v n.1-v n.2)) atTop (𝓝 0)) :
    ∃ z : Row (Slot r t) b, ∃ a : ℕ → Row (Slot r t) b, (∀ n, RepresentsC F w s (v n) (a n)) ∧
      ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (z i)) := by
  choose a ha using fun n => classes (hv n)
  have he (i) : CauchySeq (fun n => a n i) := by
    have hh : Tendsto (fun n : ℕ × ℕ => ‖a n.1 i-a n.2 i‖ₑ) atTop (𝓝 0) := by
      refine squeeze ht fun n => ?_
      rw [← (BranchEnergy.rep_sub (ha n.1 i) (ha n.2 i)).size_eq]
      exact h_le _ _ _ _ _ _
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa only [Function.comp_def,toReal_enorm,ENNReal.toReal_zero,dist_eq_norm] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh
  choose z hz using fun i => cauchySeq_tendsto_of_complete (he i)
  exact ⟨z,a,ha,hz⟩

theorem limit_row {z : Row (Slot r t) b} {a : ℕ → Row (Slot r t) b}
    (ha : ∀ n, RepresentsC F w s (v n) (a n))
    (ht : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (z i))) :
    Tendsto (fun n => hRow F w s b (v n)) atTop (𝓝 (Leaf.rowSize z)) := by
  simp_rw [fun n => Leaf.hRow_eq F w s (ha n)]
  unfold Leaf.rowSize
  simp only [← ofReal_norm]
  exact tendsto_finsetSum _ fun i _ => ENNReal.tendsto_ofReal (ht i).norm

end Curvature.Initial.HorizontalCompletion
