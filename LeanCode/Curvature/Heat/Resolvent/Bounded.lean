import Curvature.Heat.ClosedForm
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Resolvent of a closed nonnegative form

Theorem 22.12(1) (`sc:heat:resolvent`). The inclusion's Hilbert adjoint
solves the variational problem in the form domain. Composing with the
inclusion gives a bounded endomorphism of the ambient Hilbert space.
-/

open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace Curvature.Heat.ClosedForm

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (F : ClosedForm H V)

/-- The solution with the norm of the form domain on the target. -/
def resolventV : H →L[ℂ] V := F.iota.adjoint

/-- The operator acting on the ambient space for the continuous calculus. -/
def resolvent : H →L[ℂ] H := F.iota.comp F.resolventV

theorem resolvent_apply (h : H) : F.resolvent h = F.iota (F.resolventV h) := rfl

theorem inner_resolventV (h : H) (v : V) :
    ⟪v,F.resolventV h⟫_ℂ = ⟪F.iota v,h⟫_ℂ := F.iota.adjoint_inner_right v h

theorem variational (h : H) (v : V) :
    ⟪F.iota v,F.resolvent h⟫_ℂ + F.q (F.resolventV h) v = ⟪F.iota v,h⟫_ℂ :=
  (F.inner_eq_add _ _).symm.trans (F.inner_resolventV h v)

theorem eq_resolventV_iff (u : V) (h : H) : u = F.resolventV h ↔
    ∀ v, ⟪F.iota v,F.iota u⟫_ℂ + F.q u v = ⟪F.iota v,h⟫_ℂ := by
  constructor
  · rintro rfl
    exact F.variational h
  · intro hu
    exact ext_inner_left ℂ fun v =>
      (F.inner_eq_add u v).trans ((hu v).trans (F.inner_resolventV h v).symm)

/-- Uniqueness among all functions, including those with no linearity
or continuity hypotheses. -/
theorem existsUnique_resolvent : ∃! R : H → V, ∀ h v,
    ⟪F.iota v,F.iota (R h)⟫_ℂ + F.q (R h) v = ⟪F.iota v,h⟫_ℂ :=
  ⟨F.resolventV, F.variational, fun _ hR =>
    funext fun h => (F.eq_resolventV_iff _ h).mpr (hR h)⟩

theorem norm_sq_resolventV (h : H) :
    (↑(‖F.resolventV h‖ ^ 2 : ℝ) : ℂ) = ⟪F.resolvent h,h⟫_ℂ := by
  rw [F.resolvent_apply, ← F.inner_resolventV]
  simp

theorem norm_resolventV_le : ‖F.resolventV‖ ≤ 1 :=
  (ContinuousLinearMap.adjoint.norm_map F.iota).le.trans F.norm_iota_le

theorem norm_resolventV_apply_le (h : H) : ‖F.resolventV h‖ ≤ ‖h‖ := by
  simpa using F.resolventV.le_of_opNorm_le F.norm_resolventV_le h

theorem norm_resolvent_le : ‖F.resolvent‖ ≤ 1 :=
  F.resolvent.opNorm_le_bound zero_le_one fun h => by
    rw [one_mul]
    exact (F.norm_le _).trans (F.norm_resolventV_apply_le h)

theorem resolvent_selfAdjoint : IsSelfAdjoint F.resolvent := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp [resolvent, resolventV]

theorem resolvent_symmetric (x y : H) :
    ⟪F.resolvent x,y⟫_ℂ = ⟪x,F.resolvent y⟫_ℂ :=
  F.resolvent_selfAdjoint.isSymmetric x y

theorem inner_resolvent (h : H) :
    ⟪h,F.resolvent h⟫_ℂ = ↑(‖F.resolventV h‖ ^ 2 : ℝ) :=
  (F.resolvent_symmetric h h).symm.trans (F.norm_sq_resolventV h).symm

theorem resolvent_nonneg (h : H) : 0 ≤ ⟪h,F.resolvent h⟫_ℂ := by
  rw [F.inner_resolvent, Complex.zero_le_real]
  exact sq_nonneg _

theorem resolvent_le (h : H) : ⟪h,F.resolvent h⟫_ℂ ≤ ↑(‖h‖ ^ 2 : ℝ) := by
  rw [F.inner_resolvent, Complex.real_le_real]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (F.norm_resolventV_apply_le h)

theorem resolventV_injective : Function.Injective F.resolventV := by
  intro h k he
  apply F.dense.eq_of_inner_right ℂ
  intro v
  rw [← F.inner_resolventV, ← F.inner_resolventV, he]

theorem resolvent_injective : Function.Injective F.resolvent :=
  F.injective.comp F.resolventV_injective

theorem resolventV_dense : DenseRange F.resolventV := by
  have hk : F.iota.ker = ⊥ := LinearMap.ker_eq_bot.mpr F.injective
  change Dense (F.iota.adjoint.range : Set V)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← F.iota.orthogonal_ker, hk,
    Submodule.bot_orthogonal_eq_top]

theorem resolvent_dense : DenseRange F.resolvent :=
  F.dense.comp F.resolventV_dense F.iota.continuous

end Curvature.Heat.ClosedForm
