import Curvature.Heat.ClosedForm.Gradient
import Curvature.Heat.OperatorBackground
import Curvature.Heat.Resolvent.Generator

/-!
# Resolvents and connection tests

For `sc:heat:resolvent`(1) the ambient operator has exactly the
hypotheses of the bounded calculus. For (3) the compactly supported
section and its gradient are both tests. The adjoint identity with
that gradient determines the generator on the section and its
pairings against every vector in the generator domain.
-/

open scoped InnerProductSpace

noncomputable section

namespace Curvature.Heat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ClosedForm.resolvent_positiveContraction {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (F : ClosedForm H V) :
    IsPositiveContraction F.resolvent :=
  ⟨F.resolvent_selfAdjoint, F.resolvent_nonneg, F.norm_resolvent_le⟩

namespace TestGraph

variable {ι G : Type*} [AddCommGroup ι] [Module ℂ ι]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (T : TestGraph ι H G) (hd : DenseRange T.val) (hi : Function.Injective T.iota)

/-- The single test identity is integration by parts with `Z = ∇t` and
`d = ∇*∇t = -Δt`. It suffices to assume it on compact smooth sections. -/
theorem differential_generator (t : ι) (d : H)
    (h : ∀ s, ⟪T.grad t,T.grad s⟫_ℂ = ⟪d,T.val s⟫_ℂ) :
    (∃ hdom : T.val t ∈ (T.form hd hi).generator.domain,
      (T.form hd hi).generator ⟨T.val t,hdom⟩ = d) ∧
    ∀ u : (T.form hd hi).generator.domain,
      ⟪T.val t,(T.form hd hi).generator u⟫_ℂ =
        ⟪T.grad t,T.gradient ((T.form hd hi).formLift u)⟫_ℂ ∧
      ⟪T.grad t,T.gradient ((T.form hd hi).formLift u)⟫_ℂ = ⟪d,(u : H)⟫_ℂ := by
  let F := T.form hd hi
  have he (v : T.Domain) : F.q v (T.lift t) = ⟪d,F.iota v⟫_ℂ := by
    rw [show F.q = T.q from T.form_q hd hi]
    exact T.adjoint_identity _ _ h v
  have hg : (T.val t,d) ∈ F.generator.graph := by
    apply (F.mem_graph_iff_energy (T.lift t) d).mpr
    intro v
    rw [← F.q_conj, he, inner_conj_symm]
  constructor
  · have hm := LinearPMap.mem_domain_of_mem_graph hg
    exact ⟨hm,((LinearPMap.image_iff hm).mpr hg).symm⟩
  · intro u
    have hh := F.generator_energy u (T.lift t)
    rw [show F.q = T.q from T.form_q hd hi] at hh
    refine ⟨hh.symm,?_⟩
    have hu := T.adjoint_identity _ _ h (F.formLift u)
    change _ = ⟪d,F.iota (F.formLift u)⟫_ℂ at hu
    rwa [F.iota_formLift] at hu

end TestGraph
end Curvature.Heat
