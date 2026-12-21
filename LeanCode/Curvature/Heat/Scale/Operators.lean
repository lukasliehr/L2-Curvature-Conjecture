import Curvature.Heat.Scale.Operators.Action
import Curvature.Heat.Scale.Range

/-!
# Sharp operator bound on a resolvent range

Lemma `st:fm062-1:scale`, the last assertion of (2).
For every input preimage this gives an output preimage with
the interpolated norm bound. Both preimages are unique by
injectivity of the positive power.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Heat.Scale
open Interpolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsPositiveContraction R)
    (hi : Function.Injective R)
    {s M₀ M₁ : ℝ}

include hi in
theorem operator (hs : s ∈ Ioo (0:ℝ) 1) (T : H →ₗ[ℂ] H)
    (h₀ : 0 ≤ M₀) (h₁ : 0 ≤ M₁) (hT : ∀ x, ‖T x‖ ≤ M₀ * ‖x‖)
    (hD : ∀ y, ∃ z, power hR (1/2) z = T (power hR (1/2) y) ∧ ‖z‖ ≤ M₁ * ‖y‖)
    (x : H) :
    ∃ y, power hR (s/2) y = T (power hR (s/2) x) ∧
      ‖y‖ ≤ M₀^(1-s)*M₁^s * ‖x‖ := by
  have hx := (mem_iff hR hi hs (power hR (s/2) x)).mpr ⟨x,rfl⟩
  have ht := operator_size hR hi T hT hD h₀ h₁ s (power hR (s/2) x)
  have hy : T (power hR (s/2) x) ∈ (pair hR hi).finite s :=
    ⟨mem_total hR hi _,ht.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (((pair hR hi).mem_finite s).mp hx).2)⟩
  obtain ⟨y,he⟩ := (mem_iff hR hi hs _).mp hy
  change power hR (s/2) y = T (power hR (s/2) x) at he
  rw [← he] at ht
  exact ⟨y,he,operator_cancel (c_pos hs) (by positivity)
    (on_range hR hi hs x) (on_range hR hi hs y) ht⟩

end Curvature.Heat.Scale
