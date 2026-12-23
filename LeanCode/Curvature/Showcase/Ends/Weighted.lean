import Curvature.Showcase.Data.Ends
import Curvature.Showcase.Leaves.Size
import Curvature.Introduction.Development.AtlasCut

/-!
# The weighted condition of an end atlas in the labels

An end atlas of a spacetime has one chart of every leaf over its window. The labels at the time `s`
are an isometry of `(S, γ s)` with this leaf, and they carry `κ s` to the second form. So the
charts of the atlas give charts of `S` in which the components of `γ s` and `κ s` are the Cartesian
arrays of the atlas. The weighted continuity of the atlas is therefore the finiteness and the
continuity in time of the weightedSq norms of the showcase in these charts.
-/

open Set Filter MeasureTheory Manifold IsManifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase.Ends

open Weighted (exterior)

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]

section Points

variable (h : Temporal.Space I g J t) (P : Temporal.Parametrization I g J t F)

include P in
/-- The point with the label `x` at the time `r` lies on the leaf at the time `r`. -/
theorem time_point (r : J) (x : S) : h.time (F (r.val,x)) = r :=
  Subtype.ext (P.level _ r.property x)

omit [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)] in
theorem point_label (hv : ∀ p, t p ∈ J.carrier) (p : M) : F (t p,P.label p) = p :=
  congrArg Subtype.val (P.map_label ⟨t p,hv p⟩ ⟨p,rfl⟩)

include h in
/-- Time and label of a point are continuous. -/
theorem time_label_continuous : Continuous fun p : M => (t p,P.label p) :=
  h.slab.clock.continuous.prodMk P.homeo.symm.continuous.snd

end Points

variable [IsManifold 𝓘₃ ∞ S] [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {U : Set J}

/-- The chart of an end atlas at the time `r`, as a chart of the labels. -/
def labelChart (P : Temporal.Parametrization I g J t F) (A : h.EndAtlas U) (r : U) :
    OpenPartialHomeomorph S E3 :=
  ((A.slice r).pull (P.diffeo h r.val)).chart

variable {A : h.EndAtlas U}

/-- The source consists of the labels whose points at the time `r` lie outside the core. -/
theorem mem_labelChart (r : U) (x : S) :
    x ∈ (labelChart P A r).source ↔ F (r.val.val,x) ∉ A.core := by
  change P.map r.val x ∈ (A.slice r).chart.source ↔ _
  rw [(A.slice r).source, mem_compl_iff, A.slice_core]
  rfl

/-- The chart is the spatial part of the homeomorphism of the atlas. -/
theorem labelChart_apply (r : U) (x : S)
    (hx : F (r.val.val,x) ∈ (h.time ⁻¹' U) \ A.core) :
    labelChart P A r x = (A.homeo ⟨F (r.val.val,x),hx⟩).2.val :=
  A.compatible r ⟨P.map r.val x,hx.2⟩

theorem labelChart_symm [T2Space M] (r : U) (y : exterior 1) :
    (labelChart P A r).symm y.val = P.label (A.homeo.symm (r,y)).val := by
  change (P.diffeo h r.val).symm ((A.slice r).chart.symm y.val) = _
  rw [P.diffeo_symm_apply, ← A.inverse_eq, A.inverse_val]

variable [IsManifold I ∞ M] {T : ℝ} {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}
    (R : Represents h P T n γ κ)

include R

theorem metricArray_label (r : U) {y : E3} (hy : 1 < ‖y‖) (i j : Fin 3) :
    A.metricArray r y (i,j) = comp (labelChart P A r) (γ r.val.val).inner y i j -
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [labelChart, ← metricArray_entry]
  exact congrArg (fun a : EndChart.Array => a (i,j))
    ((A.slice r).pull_metricArray (P.diffeo h r.val) (R.leaf_metric r.val) hy).symm

theorem secondArray_label (r : U) {y : E3} (hy : 1 < ‖y‖) (i j : Fin 3) :
    A.secondArray r y (i,j) = comp (labelChart P A r) (κ r.val.val) y i j := by
  rw [labelChart, ← array_entry]
  exact congrArg (fun a : EndChart.Array => a (i,j))
    ((A.slice r).pull_array (P.diffeo h r.val) (R.leaf_second r.val) hy).symm

/-- Weighted continuity of an end atlas is finiteness and continuity in time of the weightedSq norms
of the components of `γ` and `κ` in the charts of the labels. -/
theorem weighted_labels_iff {φ : ℝ → OpenPartialHomeomorph S E3}
    (hφ : ∀ r : U, φ r.val.val = labelChart P A r) :
    A.WeightedContinuous ↔
      (∀ (r : U) (i j : Fin 3), weightedSq 2 1 (fun y =>
        comp (φ r.val.val) (γ r.val.val).inner y i j -
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) < ⊤) ∧
      (∀ (r : U) (i j : Fin 3), weightedSq 1 0 (fun y =>
        comp (φ r.val.val) (κ r.val.val) y i j) < ⊤) ∧
      (∀ (s : U) (i j : Fin 3), Tendsto (fun r : U => weightedSq 2 1 fun y =>
        comp (φ r.val.val) (γ r.val.val).inner y i j -
          comp (φ s.val.val) (γ s.val.val).inner y i j) (𝓝 s) (𝓝 0)) ∧
      ∀ (s : U) (i j : Fin 3), Tendsto (fun r : U => weightedSq 1 0 fun y =>
        comp (φ r.val.val) (κ r.val.val) y i j - comp (φ s.val.val) (κ s.val.val) y i j)
          (𝓝 s) (𝓝 0) := by
  simp only [hφ]
  rw [A.weightedContinuous_iff]
  refine and_congr (forall_congr' fun r => ?_) (and_congr (forall_congr' fun r => ?_)
    (and_congr (forall_congr' fun s => ?_) (forall_congr' fun s => ?_)))
  · rw [endSquare_lt_top_iff (A.metricArray_smooth r) 2 metric_exponent]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [weighted_congr (fun y hy => metricArray_label R r hy i j)]
  · rw [endSquare_lt_top_iff (A.secondArray_smooth r) 1 second_exponent]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [weighted_congr (fun y hy => secondArray_label R r hy i j)]
  · rw [tendsto_endSquare_sub_iff 2 (.of_forall A.metricArray_smooth) (A.metricArray_smooth s)
      metric_exponent]
    refine forall_congr' fun i => forall_congr' fun j => tendsto_congr fun r => ?_
    refine weighted_congr (fun y hy => ?_) 2 1
    simp only [metricArray_label R _ hy, sub_sub_sub_cancel_right]
  · rw [tendsto_endSquare_sub_iff 1 (.of_forall A.secondArray_smooth) (A.secondArray_smooth s)
      second_exponent]
    refine forall_congr' fun i => forall_congr' fun j => tendsto_congr fun r => ?_
    refine weighted_congr (fun y hy => ?_) 1 0
    simp only [secondArray_label R _ hy]

end Curvature.Showcase.Ends
