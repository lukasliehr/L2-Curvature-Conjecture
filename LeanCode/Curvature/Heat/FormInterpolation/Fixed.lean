import Curvature.Heat.FormInterpolation.Pair
import Curvature.Heat.Setting.Real.Basic

/-!
# Restriction of the K-functional to real sections

The orthogonal projections on the two real fixed spaces preserve
any decomposition of a fixed vector and decrease its cost.
Conversely a real decomposition has exactly its complex cost.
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

def pair := inclusion A.iota.toLinearMap A.iota_injective

theorem mem_pair (x : A.ambient.fixed) : x ∈ A.pair.total := Pair.mem_inclusion _ x

theorem project_decomposition (x : A.ambient.fixed) (u : H) (v : V)
    (he : u + F.iota v = x) :
    A.ambient.project u + A.iota (A.form.project v) = x := by
  apply Subtype.ext
  change A.ambient.realPart u + F.iota (A.form.realPart v) = (x : H)
  rw [← A.realPart_iota,← A.ambient.realPart_add,he,A.ambient.realPart_fixed x.property]

theorem project_cost (r : ℝ) (u : H) (v : V) :
    Pair.cost r (A.ambient.project u) (A.form.project v) ≤ Pair.cost r u v :=
  Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (A.ambient.norm_realPart_le u) 2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (A.form.norm_realPart_le v) 2) (sq_nonneg r)))

theorem interpolation_K (r : ℝ) (x : A.ambient.fixed) :
    A.pair.K r x = F.pair.K r x := by
  by_cases hr : 0 < r
  · apply le_antisymm
    · apply F.pair.le_K hr (F.mem_pair x)
      intro u v he
      exact (A.pair.K_le hr (x := A.ambient.project u) (y := A.form.project v)
        (A.project_decomposition x u v he)).trans (A.project_cost r u v)
    · apply A.pair.le_K hr (A.mem_pair x)
      intro u v he
      exact F.pair.K_le hr (x := u.val) (y := v.val) (congrArg Subtype.val he)
  · simp [Pair.K,hr]

theorem interpolation_size_eq (s : ℝ) (x : A.ambient.fixed) :
    A.pair.size s x = F.pair.size s x := by
  apply congrArg (fun f : ℝ → ℝ≥0∞ => eLpNorm f 2 logMeasure)
  funext r
  rw [Pair.weighted,Pair.weighted,A.interpolation_K]

theorem interpolation_finite_iff (s : ℝ) (x : A.ambient.fixed) :
    x ∈ A.pair.finite s ↔ (x : H) ∈ F.pair.finite s := by
  rw [Pair.mem_finite,Pair.mem_finite,and_iff_right (A.mem_pair x),
    and_iff_right (F.mem_pair _),A.interpolation_size_eq]

end Conjugation
end Curvature.Heat.ClosedForm
