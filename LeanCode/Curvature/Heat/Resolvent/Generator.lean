import Curvature.Heat.Resolvent.Bounded
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The unbounded form generator

Theorem 22.12(2) (`sc:heat:resolvent`). The graph of the generator is
exactly the set of pairs `(x,y)` with `R (x + y) = x`. This identity
also characterizes the Hilbert adjoint graph, including its domain.
-/

open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace Curvature.Heat.ClosedForm

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (F : ClosedForm H V)

def resolventEquiv : H ≃ₗ[ℂ] F.resolvent.range :=
  LinearEquiv.ofInjective F.resolvent.toLinearMap F.resolvent_injective

/-- The inverse of the resolvent minus the identity, with its exact domain. -/
def generator : H →ₗ.[ℂ] H where
  domain := F.resolvent.range
  toFun := F.resolventEquiv.symm.toLinearMap - F.resolvent.range.subtype

theorem generator_domain : F.generator.domain = F.resolvent.range := rfl

theorem generator_dense : Dense (F.generator.domain : Set H) := F.resolvent_dense

theorem generator_resolvent (h : H) :
    F.generator (F.resolventEquiv h) = h - F.resolvent h := by
  change F.resolventEquiv.symm (F.resolventEquiv h) - F.resolvent h = _
  rw [LinearEquiv.symm_apply_apply]

theorem resolvent_add_generator (u : F.generator.domain) :
    F.resolvent (u + F.generator u) = (u : H) := by
  obtain ⟨h,rfl⟩ := F.resolventEquiv.surjective u
  rw [F.generator_resolvent]
  change F.resolvent (F.resolvent h + (h - F.resolvent h)) = F.resolvent h
  rw [add_sub_cancel]

theorem mem_graph_iff (x y : H) :
    (x,y) ∈ F.generator.graph ↔ F.resolvent (x + y) = x := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u,hx,hy⟩
    change (u : H) = x at hx
    change F.generator u = y at hy
    rw [← hx, ← hy]
    exact F.resolvent_add_generator u
  · intro h
    exact ⟨F.resolventEquiv (x + y),h,by rw [F.generator_resolvent,h,add_sub_cancel_left]⟩

theorem resolvent_graph (h : H) :
    (F.resolvent h,h - F.resolvent h) ∈ F.generator.graph := by
  rw [F.mem_graph_iff, add_sub_cancel]

/-- Domain membership and the value are determined by testing the energy
against every form-domain element. -/
theorem mem_graph_iff_energy (u : V) (w : H) :
    (F.iota u,w) ∈ F.generator.graph ↔ ∀ v, F.q u v = ⟪F.iota v,w⟫_ℂ := by
  rw [F.mem_graph_iff, F.resolvent_apply, F.injective.eq_iff, eq_comm, F.eq_resolventV_iff]
  simp only [inner_add_right, add_right_inj]

/-- Regard a vector in the generator domain as a form-domain vector. -/
def formLift : F.generator.domain →ₗ[ℂ] V :=
  F.resolventV.toLinearMap.comp (F.generator.domain.subtype + F.generator.toFun)

@[simp] theorem iota_formLift (u : F.generator.domain) : F.iota (F.formLift u) = u :=
  F.resolvent_add_generator u

theorem generator_energy (u : F.generator.domain) (v : V) :
    F.q (F.formLift u) v = ⟪F.iota v,F.generator u⟫_ℂ := by
  refine (F.mem_graph_iff_energy (F.formLift u) (F.generator u)).mp ?_ v
  rw [F.iota_formLift]
  exact F.generator.mem_graph u

theorem generator_nonneg (u : F.generator.domain) : 0 ≤ ⟪(u : H),F.generator u⟫_ℂ := by
  have h := F.q_nonneg (F.formLift u)
  rwa [F.generator_energy, F.iota_formLift] at h

theorem q_resolventV (h k : H) :
    F.q (F.resolventV h) (F.resolventV k) = ⟪(F.resolvent - F.resolvent ^ 2) k,h⟫_ℂ := by
  have he := (F.mem_graph_iff_energy (F.resolventV h) (h - F.resolvent h)).mp
    (F.resolvent_graph h) (F.resolventV k)
  change F.q _ _ = ⟪F.resolvent k,h - F.resolvent h⟫_ℂ at he
  rw [he, pow_two]
  change _ = ⟪F.resolvent k - F.resolvent (F.resolvent k),h⟫_ℂ
  rw [inner_sub_left, inner_sub_right, F.resolvent_symmetric (F.resolvent k)]

theorem generator_selfAdjoint : IsSelfAdjoint F.generator := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint F.generator_dense]
  apply SetLike.ext
  rintro ⟨x,y⟩
  rw [Submodule.mem_adjoint_iff, F.mem_graph_iff]
  constructor
  · intro h
    symm
    apply ext_inner_left ℂ
    intro k
    have he : ⟪k - F.resolvent k,x⟫_ℂ - ⟪F.resolvent k,y⟫_ℂ = 0 :=
      h _ _ (F.resolvent_graph k)
    rw [inner_sub_left, sub_eq_zero, sub_eq_iff_eq_add', ← inner_add_right,
      F.resolvent_symmetric] at he
    exact he
  · intro h a b hab
    have he : ⟪a + b,x⟫_ℂ = ⟪a,x + y⟫_ℂ := by
      have hh := F.resolvent_symmetric (a + b) (x + y)
      rw [(F.mem_graph_iff a b).mp hab, h] at hh
      exact hh.symm
    rw [inner_add_left, inner_add_right, add_right_inj] at he
    exact sub_eq_zero.mpr he

theorem generator_closed : F.generator.IsClosed := F.generator_selfAdjoint.isClosed

end Curvature.Heat.ClosedForm
