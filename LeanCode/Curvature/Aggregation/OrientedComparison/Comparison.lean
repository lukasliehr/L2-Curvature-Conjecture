import Curvature.Aggregation.CompactEstimates.Estimates
import Curvature.Aggregation.GeometricGradient.Comparison
import Curvature.Aggregation.OrientedComparison.Pairs

/-!
# Summed comparison of the full caps

Lemma `st:ff136-1:comparison`. The constants `K_F` of the first adjoint and `K_S, K_G` of the
ordered comparison with the angular gradient are fixed before the test. For every test all cap
fields belong to `L²(dV)`, and the sum of `2 Re ⟨V_ν,V_ν'⟩₁` over the unordered separated pairs is
at most `∑_o Re X_o + (K_F/2+2K_S+4K_G) ∑_o W_o` over both orders.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- The summed comparison with the constant `K_F` of the first adjoint. -/
theorem summed_comparison_from (C : PrefixChoices p) (κ : ProductConstants)
    (h : ∃ K : ℝ, 1 ≤ K ∧ ∀ d : PairDatum C κ, FirstAdjoint K d) :
    ∃ K_F K_S K_G : ℝ, 0 ≤ K_F ∧ 0 ≤ K_S ∧ 0 ≤ K_G ∧ ∀ t : SignedTest C κ,
      (∀ ν ∈ t.system.Γ, MemLp (t.V ν) 2 t.X.dV) ∧ ∑ P ∈ t.pairs, t.capPair P ≤
        ∑ o ∈ t.orders, (t.crossRow o).re +
          (K_F / 2 + 2 * K_S + 4 * K_G) * ∑ o ∈ t.orders, t.W o := by
  obtain ⟨K_F,hF,H⟩ := h
  obtain ⟨K_S,K_G,hS,hG,H'⟩ := GeometricGradient.gradient_comparison C κ
  exact ⟨K_F,K_S,K_G,zero_le_one.trans hF,hS,hG,fun t => summed_comparison_of H H' t⟩

/-- **Lemma** `st:ff136-1:comparison`. There are `K_F, K_S, K_G ≥ 0`, fixed after the choices of the
prefix and the numerical bounds of the products and before the test, such that for every test all
cap fields `V_ν`, `ν ∈ Γ`, belong to `L²(dV;ℂ)` and
`∑_{ {ν,ν'} ∈ 𝒫 } 2 Re ⟨V_ν,V_ν'⟩₁ ≤ ∑_{o ∈ 𝒟} Re X_o + (K_F/2+2K_S+4K_G) ∑_{o ∈ 𝒟} W_o`. -/
theorem summed_comparison (C : PrefixChoices p) (κ : ProductConstants) :
    ∃ K_F K_S K_G : ℝ, 0 ≤ K_F ∧ 0 ≤ K_S ∧ 0 ≤ K_G ∧ ∀ t : SignedTest C κ,
      (∀ ν ∈ t.system.Γ, MemLp (t.V ν) 2 t.X.dV) ∧ ∑ P ∈ t.pairs, t.capPair P ≤
        ∑ o ∈ t.orders, (t.crossRow o).re +
          (K_F / 2 + 2 * K_S + 4 * K_G) * ∑ o ∈ t.orders, t.W o :=
  summed_comparison_from C κ (first_adjoint C κ)

end Curvature.Aggregation
