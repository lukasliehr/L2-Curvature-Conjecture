import Curvature.Recovery.Budgets.CapData

/-!
# Finite sizes and cap data of a reference product

For Lemma `st:fd179-1:domains`. On a reference product the arrays of `A`, of the curvature and all
their frame words are in `ℋ`, the arrays of `A₀`, of the potential, of `TB` and of `v = (d(Tn),Tq)`
are in `𝒩`. This gives the finite norms in the cap data of `st:fm177-1:cap-setting`, the finite
quantities `N_j` and `J_j` on the whole product, and `v ∈ L⁶(dx)`, `dv ∈ L²(dx)` on every leaf. The
sizes `D_j(t)` are finite by the unconditional part of `st:a25-cap-data:restart`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold NNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

/-! ### Square sums of finitely many entries -/

namespace Curvature.Recovery

open DivCurl (arrayNorm)

/-- The length of a finite array is in `L^p` if all the entries are. -/
theorem memLp_arrayNorm {Y κ : Type*} [Fintype κ] [MeasurableSpace Y] {μ : Measure Y} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {U : Y → κ → ℝ} (h : ∀ b, MemLp (fun y => U y b) p μ) :
    MemLp (fun y => arrayNorm (U y)) p μ := by
  refine ⟨?_,((array_entry_bounds fun b => (h b).1).2.1 hp).trans_lt
    (ENNReal.sum_lt_top.mpr fun b _ => (h b).2)⟩
  refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
  exact Finset.aestronglyMeasurable_fun_sum _ fun b _ => (h b).1.pow 2

end Curvature.Recovery

/-! ### The fields -/

namespace Curvature.LowReference.JetData

open Connection (Mat)
open DivCurl (arrayNorm)
open Harmonic (X)
open Recovery (curvatureField matrices memLp_arrayNorm spatialField temporalField temporalVector
  upper)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ : ℝ} (D : JetData S Λ)

theorem curvature_array : D.ArrayH (curvatureField D.euclidean) :=
  fun a => D.curvature_restricts a.1.1 a.1.2 a.2.1 a.2.2

theorem spatial_array : D.ArrayH (spatialField D.euclidean) :=
  fun a => D.connection_restricts a.1 a.2.1 a.2.2

theorem temporal_array : D.ArrayN (temporalField D.euclidean) :=
  fun a => D.temporal_restricts a.2.1 a.2.2

/-- The entries of `v = (d(Tn),Tq)` are in `𝒩`. -/
theorem vector_array : D.ArrayN (temporalVector D.euclidean) := by
  rintro (i | a)
  · exact (D.lapse_word [i.succ,0] ⟨i,List.mem_cons_self⟩).toN
  · exact (D.temporal_restricts a.1.succ a.2.succ).time

variable {D} {ι κ : Type*} {V : ι → D.times × X → Mat} {U : D.times × X → κ → ℝ}

theorem ArrayH.upper (hV : D.ArrayH (matrices V)) : D.ArrayH (upper V) :=
  fun a => (hV (a.1,a.2.val.1,a.2.val.2)).const_mul (Connection.sign a.2.val.1)

theorem ArrayN.upper (hV : D.ArrayN (matrices V)) : D.ArrayN (upper V) :=
  fun a => (hV (a.1,a.2.val.1,a.2.val.2)).const_mul (Connection.sign a.2.val.1)

/-- An array with entries in `𝒩` is in `L⁶(dx)` on every slice. -/
theorem ArrayN.six [Fintype κ] (hU : D.ArrayN U) (t : D.times) :
    MemLp (fun x : X => arrayNorm (U (t,x))) 6 volume :=
  memLp_arrayNorm (by norm_num) fun b => (hU b).six t

/-- An array with entries in `ℋ` is in `L²(dx)` on every slice. -/
theorem ArrayH.square [Fintype κ] (hU : D.ArrayH U) (t : D.times) :
    MemLp (fun x : X => arrayNorm (U (t,x))) 2 volume :=
  memLp_arrayNorm one_le_two fun b => (hU b).square t

end Curvature.LowReference.JetData

namespace Curvature.Recovery.Budgets.ReferenceProduct

open Connection (Skew)
open DivCurl (arrayNorm)
open Harmonic (X)
open LowReference (LowEstimates whole)
open Optical.Lapse (Framed)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S : ℝ} (D : ReferenceProduct S) {κ : Type*} [Fintype κ] {U : D.jet.times × X → κ → ℝ}

/-! ### The potential -/

theorem potential_continuous (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 S) :
    Continuous fun x : X => D.potential i (t,x) :=
  continuous_matrix fun α β => continuousOn_univ.mp
    ((D.smooth i α β).smoothOn.continuousOn.comp (by fun_prop) fun x _ => ⟨ht,mem_univ x⟩)

/-- The entries of the potential are in `𝒩`. -/
theorem potential_array : D.jet.ArrayN (matrices D.entries.B) := fun a =>
  ⟨_,D.jet.potential_entry D.normalized D.potential_continuous a.1 a.2.1 a.2.2,rfl⟩

/-- The source `□(d_W B)` has entries in `𝒩`. -/
theorem wave_array (W : List (Fin 3)) :
    D.jet.ArrayN (waveWord D.jet.euclidean (matrices D.entries.B) W) :=
  fun b => ((D.potential_array b).spatial W).box

/-! ### Finite sizes -/

theorem slice_six (hU : D.jet.ArrayN U) (s : D.framed.J) :
    D.framed.slab.leaves.slice 6 U s < ⊤ := by
  refine ((D.framed.measure_comparable s).extended_norm 6 _).trans_lt ?_
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
    ENNReal.ofReal_ne_top) ?_
  refine (eLpNorm_congr_ae (.of_forall fun x => ?_)).trans_lt (hU.six s).2
  exact congrArg (fun p => arrayNorm (U p)) (D.framed_leaf s x)

/-- The quantities `N_j` are finite on the whole product, for every `j ≥ 0`. -/
theorem sizeN_lt_top (j : ℕ) : D.framed.slab.sizeN (whole D.framed) D.entries j < ⊤ := by
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  obtain ⟨K₁,h₁⟩ := D.slice_bound (D.jet.curvature_array.jet i)
  obtain ⟨K₂,h₂⟩ := D.slice_bound (D.jet.spatial_array.jet (i + 1))
  obtain ⟨K₃,h₃⟩ := D.slice_bound (D.jet.spatial_array.time.jet i)
  obtain ⟨K₄,h₄⟩ := D.slice_bound (D.potential_array.jet (i + 1))
  obtain ⟨K₅,h₅⟩ := D.slice_bound (D.potential_array.time.jet i)
  refine lt_of_le_of_lt (b := ((K₁ + K₂ + K₃ + K₄ + K₅ : ℝ≥0) : ℝ≥0∞)) (iSup_le fun s => ?_)
    ENNReal.coe_lt_top
  push_cast
  exact add_le_add (add_le_add (add_le_add (add_le_add (h₁ _) (h₂ _)) (h₃ _)) (h₄ _)) (h₅ _)

/-- The quantities `J_j` are finite on the whole product, for every `j ≥ 0`. -/
theorem sizeJ_lt_top (j : ℕ) : D.framed.slab.sizeJ (whole D.framed) D.entries j < ⊤ := by
  refine ENNReal.sum_lt_top.mpr fun w _ => ?_
  obtain ⟨K,hK⟩ := D.slice_bound (D.wave_array (List.ofFn w)).grad
  exact Leaves.bulk_lt_top ENNReal.coe_lt_top (fun s => hK _)
    (fun p => (D.framed.lapse_range p).2) isCompact_Icc.measure_lt_top

/-! ### Cap data -/

/-- **The cap data.** The low estimates with the constant `C_l` give the data of
`st:fm177-1:cap-setting` with `Λ = 2`, `L = 8 C_l` and `C_S = C_H = C_l`. -/
theorem cap_setting {Φ : FaceFamily Aggregation.CapInputs.hilbertModel
      (Aggregation.CapInputs.hilbertMetric D.jet.slabMetric)
      (Optical.NormalizedPhase.Product.cutClock D.jet.times)} {Cl η : ℝ}
    (h : LowEstimates D.framed D.entries Φ Cl η) :
    CapSetting D.framed D.entries η (8 * Cl) Cl Cl where
  positive := h.positive
  small := h.small
  one_le := by linarith [h.one_le]
  one_le_S := h.one_le
  one_le_H := h.one_le
  potential_six s := D.slice_six D.potential_array.upper s
  potential_grad s := D.slice_lt_top D.potential_array.upper.grad s
  poisson i α β p := by
    have hp := (FramedSlab.normalized_iff.mp D.entries_normalized i α β p.1).2.2 p.2
    exact Eq.mp (congrArg (fun q => -D.jet.euclidean.lap (fun q => D.entries.B i q α β) q =
      curlA D.jet.euclidean i q α β) (D.framed_leaf p.1 p.2)) hp
  low s := (cap_low h s).1
  low_grad s := (cap_low h s).2
  scalar s := (h.leaf s).cap
  finite r s := ⟨D.slice_lt_top (D.jet.curvature_array.jet r) s,
    D.slice_lt_top (D.jet.spatial_array.upper.jet r) s,
    D.slice_lt_top (D.jet.spatial_array.upper.time.jet r) s⟩
  finite_pos r s := ⟨D.slice_lt_top (D.jet.temporal_array.upper.jet r) s,
    D.slice_lt_top (D.potential_array.upper.grad.jet (r + 1)) s,
    D.slice_lt_top (D.potential_array.upper.time.jet r) s⟩

/-- Every cap has finite `D_j(t)`. -/
theorem geometricSize_lt_top {Φ : FaceFamily Aggregation.CapInputs.hilbertModel
      (Aggregation.CapInputs.hilbertMetric D.jet.slabMetric)
      (Optical.NormalizedPhase.Product.cutClock D.jet.times)} {Cl η : ℝ}
    (h : LowEstimates D.framed D.entries Φ Cl η) (j : ℕ) (s : D.framed.J) :
    D.framed.slab.geometricSize η j s < ⊤ :=
  (CapWords.cap_restart 0 (fun _ => 1) (fun _ _ => le_rfl) (D.cap_setting h)
    (whole D.framed)).1 ⟨s.val,s.property⟩ j

/-! ### The temporal vector -/

/-- On each leaf `v = (d(Tn),Tq)` is in `L⁶(dx)` and `dv` is in `L²(dx)`. -/
theorem vector_mem (s : D.framed.J) :
    MemLp (fun x => arrayNorm (temporalVector D.jet.euclidean (D.framed.leaf s x))) 6 volume ∧
      MemLp (fun x => arrayNorm (grad D.jet.euclidean (temporalVector D.jet.euclidean)
        (D.framed.leaf s x))) 2 volume := by
  simp only [D.framed_leaf]
  exact ⟨D.jet.vector_array.six s,D.jet.vector_array.grad.square s⟩

end Curvature.Recovery.Budgets.ReferenceProduct
