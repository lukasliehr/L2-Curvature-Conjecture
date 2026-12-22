import Curvature.Heat.Bernstein
import Curvature.Heat.SymbolCalculus.Basic

/-!
# Resolvents, real minimizers and parameter-wise Bernstein limits

Only pointwise operator continuity in the symbol is required. In
particular, the equivalences to the fixed list space can have different
norms at every parameter.
-/

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
noncomputable section

namespace Curvature.Heat.Parameter

section Algebra
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace I]
    (A : I → Symbol →ₐ[ℝ] (E →L[ℝ] E))

/-- Polynomial functional calculus followed by a pointwise Bernstein limit. -/
theorem of_resolvent (hc : ∀ t, Continuous (A t))
    (hR : ∀ {u : I → E}, StronglyMeasurable u →
      StronglyMeasurable (fun t => A t coord (u t)))
    (g : Symbol) {u : I → E} (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun t => A t g (u t)) := by
  let B := Polynomial.toContinuousMapOnAlgHom (R := ℝ) Y
  have hp (p : Polynomial ℝ) : ∀ {w : I → E}, StronglyMeasurable w →
      StronglyMeasurable (fun t => A t (B p) (w t)) := by
    induction p using Polynomial.induction_on with
    | C a =>
      intro w hw
      have he : Polynomial.C a = a • (1 : Polynomial ℝ) := by
        rw [← Algebra.algebraMap_eq_smul_one]; rfl
      simp only [he,map_smul,map_one]
      exact hw.const_smul a
    | add p q hp hq =>
      intro w hw
      simp only [map_add,add_apply]
      exact (hp hw).add (hq hw)
    | monomial n a h =>
      intro w hw
      have he : B Polynomial.X = coord := Polynomial.toContinuousMapOn_X_eq_restrict_id Y
      rw [pow_succ,← mul_assoc,map_mul,he]
      simp only [map_mul] at h ⊢
      exact h (hR hw)
  refine stronglyMeasurable_of_tendsto atTop (fun n => hp (Bernstein.polynomial n g) hu)
    (tendsto_pi_nhds.mpr fun t => ?_)
  have h : Continuous (fun f => A t f (u t)) := (hc t).clm_apply continuous_const
  exact (h.tendsto g).comp (Bernstein.uniform g)

end Algebra

section Real
attribute [local instance] InnerProductSpace.complexToReal

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {F : ClosedForm H V} (A : F.Conjugation)

def solution (x : A.ambient.fixed) : A.form.fixed :=
  ⟨F.resolventV x, by
    rw [A.form.mem_fixed,A.diagonalV,A.ambient.fixed_apply]⟩

theorem solution_value (x : A.ambient.fixed) :
    A.iota (solution A x) = A.op coord x := by
  rw [A.op_coord]
  rfl

theorem variational (x : A.ambient.fixed) (v : A.form.fixed) :
    ⟪v,solution A x⟫_ℝ = ⟪A.iota v,x⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← A.form.fixed_inner,← A.ambient.fixed_inner]
  exact F.inner_resolventV x v

theorem error_identity (x : A.ambient.fixed) (v : A.form.fixed) {D : ℝ}
    (hd : ‖v‖ ^ 2 = ‖A.iota v‖ ^ 2 + D) :
    ‖A.iota v - x‖ ^ 2 + D =
      dist v (solution A x) ^ 2 + (‖x‖ ^ 2 - ‖solution A x‖ ^ 2) := by
  rw [dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,variational,hd]
  ring

end Real
end Curvature.Heat.Parameter
