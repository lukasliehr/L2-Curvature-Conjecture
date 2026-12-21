import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Compact bounds for derivatives

For `st:alignment:broad-frame:background` a nonempty compact
set attains the largest derivative norm. No choice of a point
is needed for the zero bound on an empty set.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Alignment

theorem maximum {X : Type*} [TopologicalSpace X] {K : Set X} {g : X → ℝ}
    (hk : IsCompact K) (hn : K.Nonempty) (hg : ContinuousOn g K) :
    ∃ x ∈ K, ∀ y ∈ K, g y ≤ g x := by
  obtain ⟨x,hx,he⟩ := hk.exists_isMaxOn hn hg
  exact ⟨x,hx,fun _ hy => he hy⟩

theorem derivative_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω K : Set E} {f : E → F}
    (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hk : IsCompact K) (hs : K ⊆ Ω) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ (K = ∅ → B = 0) ∧
      ∀ x ∈ K, ‖iteratedFDerivWithin ℝ m f Ω x‖ ≤ B := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨0,le_rfl,fun _ => rfl,by simp [h]⟩
  have hc := (hf.continuousOn_iteratedFDerivWithin
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m) ho.uniqueDiffOn).norm.mono hs
  obtain ⟨x,_,hb⟩ := maximum hk h hc
  exact ⟨_,norm_nonneg _,fun he => (h.ne_empty he).elim,hb⟩

end Curvature.Alignment
