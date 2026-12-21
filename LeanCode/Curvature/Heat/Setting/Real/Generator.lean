import Curvature.Heat.Setting.Real.Basic

/-!
# The real generator

The real resolvent has dense range in the real Hilbert space.
Its inverse is taken exactly on this range. Injectivity on
the full complex space identifies the graph of the resulting
operator with the restriction of the complex graph.
-/

open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ComplexOrder
noncomputable section

namespace Curvature.Heat

attribute [local instance] InnerProductSpace.complexToReal


namespace ClosedForm.Conjugation
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {F : ClosedForm H V} (A : Conjugation F)

theorem realPart_resolvent (v : H) :
    A.ambient.realPart (F.resolvent v) = F.resolvent (A.ambient.realPart v) := by
  change _ = (F.resolvent.restrictScalars ℝ) _
  rw [Heat.Conjugation.realPart_apply,Heat.Conjugation.realPart_apply,map_smul,map_add,
    A.diagonal]
  rfl

theorem resolvent_dense : DenseRange A.resolvent := by
  apply (A.ambient.dense_project F.resolvent_dense).mono
  rintro _ ⟨x,rfl⟩
  exact ⟨A.ambient.project x,Subtype.ext (A.realPart_resolvent x).symm⟩

theorem mem_resolvent_range (x : A.ambient.fixed) :
    x ∈ A.resolvent.range ↔ (x : H) ∈ F.resolvent.range := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,rfl⟩
  · rintro ⟨v,hv⟩
    have hv' : F.resolvent v = x := hv
    have h : v ∈ A.ambient.fixed := by
      rw [Heat.Conjugation.mem_fixed]
      apply F.resolvent_injective
      rw [← A.diagonal,hv',A.ambient.fixed_apply]
    exact ⟨⟨v,h⟩,Subtype.ext hv'⟩

def resolventEquiv : A.ambient.fixed ≃ₗ[ℝ] A.resolvent.range :=
  LinearEquiv.ofInjective A.resolvent.toLinearMap A.resolvent_injective

def generator : A.ambient.fixed →ₗ.[ℝ] A.ambient.fixed where
  domain := A.resolvent.range
  toFun := A.resolventEquiv.symm.toLinearMap - A.resolvent.range.subtype

theorem generator_domain : A.generator.domain = A.resolvent.range := rfl
theorem generator_dense : Dense (A.generator.domain : Set A.ambient.fixed) := A.resolvent_dense

theorem generator_resolvent (x : A.ambient.fixed) :
    A.generator (A.resolventEquiv x) = x - A.resolvent x := by
  change A.resolventEquiv.symm (A.resolventEquiv x) - A.resolvent x = _
  rw [LinearEquiv.symm_apply_apply]

theorem generator_apply (u : A.generator.domain) :
    (A.generator u : H) = F.generator
      ⟨((u : A.ambient.fixed) : H),(A.mem_resolvent_range _).mp u.property⟩ := by
  obtain ⟨x,rfl⟩ := A.resolventEquiv.surjective u
  rw [A.generator_resolvent]
  exact (F.generator_resolvent x).symm

end ClosedForm.Conjugation
end Curvature.Heat
