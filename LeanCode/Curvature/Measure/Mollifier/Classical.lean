import Curvature.Weighted.WeakCalculus.Partial

/-!
# From classical derivatives to the full weak derivative array

The permutation is needed because differentiating a weak equation appends
one test derivative, whereas the new classical derivative is outermost.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff

namespace Curvature.Sobolev

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasWeakDeriv_directional {Ω : Opens V} {f : V → E} {μ : Measure V}
    [μ.IsAddHaarMeasure] (hf : ContDiffOn ℝ ∞ f Ω) (vs : List V) :
    HasWeakDeriv μ Ω vs f (directional vs f) := by
  induction vs with
  | nil =>
    exact HasWeakDeriv.refl (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
  | cons v vs ih =>
    have hd : ContDiffOn ℝ 1 (directional vs f) Ω := by
      have h := directional_contDiffOn (k := 1) (j := 1 + vs.length) (vs := vs)
        Ω.isOpen (hf.of_le (by exact_mod_cast (le_top : ((1 + vs.length : ℕ) : ℕ∞) ≤ ⊤)))
        le_rfl
      simpa using h
    exact (ih.append (hasWeakDeriv_of_contDiffOn hd v)).perm (List.perm_append_comm)

theorem hasWeakPartial_of_contDiffOn {d : ℕ} {Ω : Opens (Domain d)} {f : Domain d → E}
    (hf : ContDiffOn ℝ ∞ f Ω) (α : MultiIndex d) :
    HasWeakPartial Ω α f (directional (coordinateDirections α) f) :=
  hasWeakDeriv_directional hf _

end Curvature.Sobolev
