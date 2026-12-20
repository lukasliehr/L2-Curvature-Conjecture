import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth primitives and the Lebesgue number for a compact cover

Lemmas 17.3 and 17.4 (`st:xb-019:smooth-primitive` and
`st:fm019-1:lebesgue-number`). Total functions are used on an open set,
so arbitrary values outside the domain are allowed.
-/

open Metric Set
open scoped ContDiff

namespace Curvature

theorem smooth_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (ho : IsOpen U) (hc : Convex ℝ U) {w : E → E →L[ℝ] ℝ}
    (hw : ContDiffOn ℝ ∞ w U) (hd : ∀ x ∈ U, ∀ v z, fderiv ℝ w x v z = fderiv ℝ w x z v) :
    ∃ P : E → ℝ, ContDiffOn ℝ ∞ P U ∧ ∀ x ∈ U, HasFDerivAt P (w x) x := by
  obtain ⟨P, hP⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric
    ho (hw.differentiableOn (by simp)) hd
  refine ⟨P, (contDiffOn_infty_iff_fderiv_of_isOpen ho).mpr ⟨?_, ?_⟩, hP⟩
  · exact fun x hx => (hP x hx).differentiableAt.differentiableWithinAt
  · exact hw.congr fun x hx => (hP x hx).fderiv

theorem lebesgue_number {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    {ι : Sort*} (W : ι → Set K) (ho : ∀ i, IsOpen (W i)) (hc : ⋃ i, W i = univ) :
    ∃ r : ℝ, 0 < r ∧ ∀ D : Set K, (∀ x ∈ D, ∀ y ∈ D, dist x y < r) → ∃ i, D ⊆ W i := by
  obtain ⟨r, hr, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc.ge
  refine ⟨r, hr, fun D hd => ?_⟩
  rcases D.eq_empty_or_nonempty with hD|⟨x, hx⟩
  · obtain ⟨x⟩ := ‹Nonempty K›
    obtain ⟨i, _⟩ := h x (mem_univ _)
    exact ⟨i, hD ▸ empty_subset _⟩
  obtain ⟨i, hi⟩ := h x (mem_univ _)
  exact ⟨i, fun y hy => hi (mem_ball.mpr (hd y hy x hx))⟩

end Curvature
