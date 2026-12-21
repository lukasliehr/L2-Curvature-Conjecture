import Curvature.Graph.WeakCoordinates.Second
import Curvature.Weighted.Products.Basic
import Curvature.Sobolev.SmoothWeak

/-!
# Cartesian classes of the weak coordinate jets

Index each weak derivative once by its multi-index and use the sum
of the Lᵖ norms through order two. On the second derivative, the
two orders of a mixed pair represent the same weak partial.

See `st:fm030-1:weak-coordinates`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Graph
open Sobolev
open Green (LocalLp)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {Ω : Opens X} {f g : X → E}
    {A : X → X →L[ℝ] E} {H : X → X →L[ℝ] X →L[ℝ] E}
    {P : OpenPartialHomeomorph X X} {η : X → ℝ} {K : Set X}
open Mixed
open Weighted (JetIndex degree derivative coordinateDirections_step coordinateDirections_unit)

/-- Local membership using real smooth compact tests and multi-indices. -/
def LocalW2 (Ω : Opens X) (p : ℝ≥0∞) (f : X → E) : Prop :=
  ∀ α ∈ indices 3 2, ∃ g, LocalLp volume Ω p g ∧ HasWeakPartial Ω α f g

def weakSize (Ω : Opens X) (p : ℝ≥0∞) (f : X → E) (K : Set X) : ℝ≥0∞ :=
  ∑ α : JetIndex 2, eLpNorm (derivative Ω α.val f) p (volume.restrict K)

theorem order_two_cases {α : MultiIndex 3} (ha : degree α ≤ 2) :
    α = 0 ∨ (∃ i, α = unitIndex i) ∨ ∃ i j, α = unitIndex i + unitIndex j := by
  induction α using index_induction with
  | base => exact Or.inl rfl
  | step a i ih =>
    rw [Weighted.degree_step] at ha
    rcases ih (by omega) with rfl|⟨j,rfl⟩|⟨j,k,rfl⟩
    · exact Or.inr (Or.inl ⟨i,zero_add _⟩)
    · exact Or.inr (Or.inr ⟨j,i,rfl⟩)
    · simp at ha

theorem second_directions (i j : Fin 3) :
    (coordinateDirections (unitIndex i + unitIndex j)).Perm [axis i,axis j] := by
  simpa only [coordinateDirections_unit,List.cons_append,List.nil_append] using
    coordinateDirections_step (unitIndex i) j

theorem WeakTwo.localW2 (h : WeakTwo Ω p f A H) : LocalW2 Ω p f := by
  intro α hα
  rcases order_two_cases (Weighted.mem_indices.mp hα) with rfl|⟨i,rfl⟩|⟨i,j,rfl⟩
  · refine ⟨f,h.value,?_⟩
    rw [HasWeakPartial,coordinateDirections_zero]
    exact HasWeakDeriv.refl (h.weak 0).source
  · refine ⟨_,h.first i,?_⟩
    rw [HasWeakPartial,coordinateDirections_unit]
    exact h.weak i
  exact ⟨_,h.second i j,(h.hessian i j).perm (second_directions i j).symm⟩

theorem localW2_two [CompleteSpace E] : LocalW2 Ω 2 f ↔ Weighted.LocalSobolev Ω 2 f := by
  constructor
  · intro h
    have h₀ := h 0 (Weighted.mem_indices.mpr (by simp))
    obtain ⟨g,hg,hg'⟩ := h₀
    rw [HasWeakPartial,coordinateDirections_zero] at hg'
    have hz : LocalLp volume Ω 2 f := by
      intro K hK hk
      exact (hg K hK hk).ae_eq (((weakDeriv_nil_iff.mp hg').2.symm).filter_mono
        (ae_mono (Measure.restrict_mono_set _ hK)))
    exact ⟨hz,fun α => h α.val α.property⟩
  exact fun h α hα => h.exists_deriv ⟨α,hα⟩

variable [CompleteSpace E]

theorem LocalW2.slot (h : LocalW2 Ω p f) {α : MultiIndex 3} (hα : degree α ≤ 2) :
    LocalLp volume Ω p (derivative Ω α f) ∧ HasWeakPartial Ω α f (derivative Ω α f) := by
  obtain ⟨g,hg,hd⟩ := h α (Weighted.mem_indices.mpr hα)
  refine ⟨fun K hK hk => (hg K hK hk).ae_eq ?_,Weighted.derivative_spec hd⟩
  exact (Weighted.derivative_unique hd).symm.filter_mono
    (ae_mono (Measure.restrict_mono_set _ hK))

theorem LocalW2.size_lt_top (h : LocalW2 Ω p f) (hK : K ⊆ Ω) (hk : IsCompact K) :
    weakSize Ω p f K < ⊤ := by
  rw [weakSize,ENNReal.sum_lt_top]
  exact fun a _ => ((h.slot (Weighted.mem_indices.mp a.property)).1 K hK hk).2

theorem LocalW2.wloc (h : LocalW2 Ω p f) : Harmonic.Wloc Ω 2 p f := by
  intro V hk hs
  refine Harmonic.wkp_of_cartesian (U := fun α => derivative Ω α f) ?_
  intro α hα
  obtain ⟨hm,hd⟩ := h.slot (Weighted.mem_indices.mp hα)
  exact ⟨HasWeakDeriv.restrict hd (subset_closure.trans hs),
    (hm _ hs hk).mono_measure (Measure.restrict_mono_set _ subset_closure)⟩

end Curvature.Graph
