import Curvature.Graph.WeakCoordinates

/-!
# Local Sobolev regularity in a smooth overlapping chart

Only the part of the coordinate transition mapping the prescribed
source into the initial domain is used. Work with the derivative
arrays on that overlap so the statement is independent of the total
values chosen off either open set.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Weighted

open Sobolev (HasWeakPartial HasWeakDeriv axis)
open Graph (WeakOne src tgt)
open Mixed (unitIndex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω U : Region} {s : ℕ} {f : X → E} {P : OpenPartialHomeomorph X X}

theorem LocalSobolev.weak_one (hf : LocalSobolev Ω 1 f) :
    WeakOne Ω 2 f (Graph.first Ω f) := by
  refine ⟨hf.localL2,fun i => ?_,fun i => ?_⟩
  · simp only [Graph.first_axis]
    exact hf.partial_local (by simp)
  · simp only [Graph.first_axis]
    exact hf.first_weak i

omit [CompleteSpace E] in
theorem of_weak_one {A : X → X →L[ℝ] E} (h : WeakOne Ω 2 f A) :
    LocalSobolev Ω 1 f := by
  refine ⟨h.value,fun α => ?_⟩
  have ha := mem_indices.mp α.property
  obtain ⟨a,hm⟩ := α
  dsimp only at ha
  rcases Graph.order_two_cases (show degree a ≤ 2 by omega) with
    rfl|⟨i,rfl⟩|⟨i,j,rfl⟩
  · refine ⟨f,h.value,?_⟩
    rw [HasWeakPartial,Sobolev.coordinateDirections_zero]
    exact HasWeakDeriv.refl (h.weak 0).source
  · refine ⟨_,h.first i,?_⟩
    rw [HasWeakPartial,coordinateDirections_unit]
    exact h.weak i
  · simp at ha

theorem LocalSobolev.comp_chart (hf : LocalSobolev (tgt P) s f) (hs : s ≤ 2)
    (hp : ContDiffOn ℝ ∞ P P.source) (hi : ContDiffOn ℝ 1 P.symm P.target) :
    LocalSobolev (src P) s (f ∘ P) := by
  interval_cases s
  · exact localSobolev_zero.mpr (Graph.local_comp hi hf.localL2)
  · exact of_weak_one (hf.weak_one.comp le_rfl hp hi)
  · exact Graph.localW2_two.mp (((Graph.localW2_two.mpr hf).comp le_rfl hp hi).1)

theorem LocalSobolev.comp_open (hf : LocalSobolev Ω s f) (hs : s ≤ 2)
    (hp : ContDiffOn ℝ ∞ P P.source) (hi : ContDiffOn ℝ ∞ P.symm P.target)
    (hu : (U : Set X) ⊆ P.source) (hm : MapsTo P U Ω) :
    LocalSobolev U s (f ∘ P) := by
  let Q := P.restrOpen U U.isOpen
  have ht : tgt Q ≤ Ω := by
    intro x hx
    have hh : x ∈ P.target ∧ P.symm x ∈ U := hx
    exact P.right_inv hh.1 ▸ hm hh.2
  have h₁ : ContDiffOn ℝ ∞ Q Q.source := hp.mono inter_subset_left
  have h₂ : ContDiffOn ℝ 1 Q.symm Q.target :=
    (hi.of_le (by simp)).mono inter_subset_left
  exact ((hf.restrict ht).comp_chart hs h₁ h₂).restrict (fun _ hx => ⟨hu hx,hx⟩)

end Curvature.Weighted
