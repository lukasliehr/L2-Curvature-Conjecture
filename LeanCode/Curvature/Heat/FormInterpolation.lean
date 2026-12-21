import Curvature.Heat.FormInterpolation.Complex
import Curvature.Heat.FormInterpolation.Quarter

/-!
# The half norm of a connection form

Proposition `sc:heat:form-interpolation`. The real assertion
uses precisely the fixed subspaces of the two complex endpoints,
with their inherited norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Heat.ClosedForm

attribute [local instance] InnerProductSpace.complexToReal
open Interpolation
namespace Conjugation
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {F : ClosedForm H V} (A : Conjugation F)

theorem interpolation_mem (x : A.ambient.fixed) :
    x ∈ A.pair.finite (1/2) ↔ x ∈ A.fixedQuarter.range :=
  (A.interpolation_finite_iff _ x).trans ((F.interpolation_mem _).trans
    (A.fixedQuarter_range x).symm)

theorem interpolation_size (x : A.ambient.fixed) :
    A.pair.size (1/2) (A.fixedQuarter x) ^ 2 = ENNReal.ofReal (c (1/2)) * ‖x‖ₑ ^ 2 := by
  rw [A.interpolation_size_eq,A.fixedQuarter_apply,F.interpolation_size]
  rfl

theorem interpolation_infinite {x : A.ambient.fixed} (hx : x ∉ A.fixedQuarter.range) :
    A.pair.size (1/2) x = ⊤ := by
  rw [A.interpolation_size_eq]
  exact F.interpolation_infinite (mt (A.fixedQuarter_range x).mpr hx)

theorem interpolation_norm (x : A.ambient.fixed) (h : A.fixedQuarter x ∈ A.pair.finite (1/2)) :
    A.pair.seminorm (1/2) ⟨A.fixedQuarter x,h⟩ ^ 2 = c (1/2) * ‖x‖ ^ 2 := by
  have he := congrArg ENNReal.toReal (A.interpolation_size x)
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (c_pos (by norm_num : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1)).le,ENNReal.toReal_pow,toReal_enorm] at he
  exact he

theorem interpolation_norm_eq (x : A.ambient.fixed) (h : A.fixedQuarter x ∈ A.pair.finite (1/2)) :
    A.pair.seminorm (1/2) ⟨A.fixedQuarter x,h⟩ = √(c (1/2)) * ‖x‖ := by
  rw [← Real.sqrt_sq (show 0 ≤ A.pair.seminorm (1/2) ⟨A.fixedQuarter x,h⟩ from ENNReal.toReal_nonneg),
    A.interpolation_norm,Real.sqrt_mul
      (c_pos (by norm_num : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1)).le,Real.sqrt_sq (norm_nonneg _)]

theorem form_interpolation :
    A.pair.finite (1/2) = A.fixedQuarter.range ∧ Function.Injective A.fixedQuarter ∧
    ∀ x : A.ambient.fixed,
      A.pair.size (1/2) (A.fixedQuarter x) ^ 2 = ENNReal.ofReal (c (1/2)) * ‖x‖ₑ ^ 2 :=
  ⟨SetLike.ext A.interpolation_mem,A.fixedQuarter_injective,A.interpolation_size⟩

end Conjugation
end Curvature.Heat.ClosedForm
