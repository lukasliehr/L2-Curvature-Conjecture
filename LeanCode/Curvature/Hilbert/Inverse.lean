import Curvature.Sobolev.Operators
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Resolvents and coercive form operators

The resolvent permits distinct source and target spaces. Coercivity uses a
real Hilbert space, with no symmetry requirement on the bilinear form.
-/

open scoped Ring InnerProductSpace

noncomputable section

namespace Curvature.Hilbert

section Resolvent

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Lemma 6.20 (`sc:hilbert:resolvent`), part (1). -/
theorem resolvent_identity (A B : E ≃L[ℝ] F) :
    B.symm.toContinuousLinearMap - A.symm.toContinuousLinearMap =
      -(B.symm.toContinuousLinearMap.comp
        ((B.toContinuousLinearMap - A.toContinuousLinearMap).comp A.symm.toContinuousLinearMap)) := by
  ext x
  simp

/-- The perturbed inverse is constructed before its norm is estimated. -/
theorem local_inverse [CompleteSpace E] (A : E ≃L[ℝ] F) (B : E →L[ℝ] F)
    (h : ‖A.symm.toContinuousLinearMap.comp (B - A.toContinuousLinearMap)‖ < 1) :
    ∃ e : E ≃L[ℝ] F, e.toContinuousLinearMap = B ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ ‖A.symm.toContinuousLinearMap‖ /
        (1 - ‖A.symm.toContinuousLinearMap.comp (B - A.toContinuousLinearMap)‖) := by
  let S := A.symm.toContinuousLinearMap
  let T := S.comp (B - A.toContinuousLinearMap)
  let R := (1 + T)⁻¹ʳ
  obtain ⟨_, _, h₁, h₂, hn⟩ := Sobolev.neumann T h
  have he (x : E) : (1 + T) x = S (B x) := by simp [T, S]
  have hl : Function.LeftInverse (R.comp S) B := by
    intro x
    rw [ContinuousLinearMap.comp_apply, ← he]
    exact DFunLike.congr_fun h₂ x
  have hr : Function.RightInverse (R.comp S) B := by
    intro y
    apply A.symm.injective
    change S (B (R (S y))) = S y
    rw [← he]
    exact DFunLike.congr_fun h₁ (S y)
  refine ⟨ContinuousLinearEquiv.equivOfInverse B (R.comp S) hl hr, rfl, ?_⟩
  change ‖R.comp S‖ ≤ ‖S‖ / (1 - ‖T‖)
  rw [div_eq_inv_mul]
  exact (R.opNorm_comp_le S).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

end Resolvent

section Coercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M α : ℝ} (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (ha : ∀ v w, |a v w| ≤ M * ‖v‖ * ‖w‖)

/-- Definition 6.15 (`st:hilbert-a:form-operator`). -/
def formOperator : H →L[ℝ] StrongDual ℝ H :=
  a.mkContinuous₂ M (by simpa only [Real.norm_eq_abs] using ha)

theorem formOperator_apply (v w : H) : formOperator a ha v w = a v w := rfl

theorem formOperator_bound (hM : 0 ≤ M) :
    ‖formOperator a ha‖ ≤ M ∧ ∀ v, ‖formOperator a ha v‖ ≤ M * ‖v‖ := by
  have h : ‖formOperator a ha‖ ≤ M := a.mkContinuous₂_norm_le hM _
  exact ⟨h, (formOperator a ha).le_of_opNorm_le h⟩

variable [CompleteSpace H]

/-- The resulting equivalence maps `u` to evaluation of the *first* slot
at `u`. The real Riesz representation preserves this order. -/
theorem formOperator_equiv (hα : 0 < α) (hc : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) :
    ∃ e : H ≃L[ℝ] StrongDual ℝ H, e.toContinuousLinearMap = formOperator a ha := by
  have h : IsCoercive (formOperator a ha) := ⟨α, hα, fun v => by
    simpa only [formOperator_apply, sq, mul_assoc] using hc v⟩
  let R : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  refine ⟨h.continuousLinearEquivOfBilin.trans R, ?_⟩
  ext v w
  exact h.continuousLinearEquivOfBilin_apply v w

/-- Theorem 6.17 (`sc:hilbert:coercive`). In the zero solution case the
estimate is immediate, so the cancellation step never divides by zero. -/
theorem coercive_inverse (hα : 0 < α) (hc : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) :
    ∃ S : StrongDual ℝ H →L[ℝ] H,
      (∀ ℓ : StrongDual ℝ H, ∃! u, ∀ z, a u z = ℓ z) ∧
      (formOperator a ha).comp S = ContinuousLinearMap.id ℝ _ ∧
      S.comp (formOperator a ha) = ContinuousLinearMap.id ℝ _ ∧
      (∀ ℓ, ‖S ℓ‖ ≤ α⁻¹ * ‖ℓ‖) ∧ ‖S‖ ≤ α⁻¹ := by
  obtain ⟨e, he⟩ := formOperator_equiv a ha hα hc
  have eval (v w : H) : e v w = a v w := by
    change e.toContinuousLinearMap v w = _
    rw [he, formOperator_apply]
  have hsolve (ℓ : StrongDual ℝ H) (z : H) : a (e.symm ℓ) z = ℓ z := by
    rw [← eval, e.apply_symm_apply]
  have bound (ℓ : StrongDual ℝ H) : ‖e.symm ℓ‖ ≤ α⁻¹ * ‖ℓ‖ := by
    rw [le_inv_mul_iff₀ hα]
    rcases (norm_nonneg (e.symm ℓ)).eq_or_lt with hzero | hpos
    · simpa only [← hzero, mul_zero] using norm_nonneg ℓ
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_assoc, ← sq]
    calc
      _ ≤ a (e.symm ℓ) (e.symm ℓ) := hc _
      _ = ℓ (e.symm ℓ) := hsolve _ _
      _ ≤ ‖ℓ (e.symm ℓ)‖ := le_abs_self _
      _ ≤ _ := ℓ.le_opNorm _
  refine ⟨e.symm.toContinuousLinearMap, ?_, ?_, ?_, bound,
    e.symm.toContinuousLinearMap.opNorm_le_bound (inv_pos.mpr hα).le bound⟩
  · intro ℓ
    refine ⟨e.symm ℓ, hsolve ℓ, fun u hu => e.injective ?_⟩
    rw [e.apply_symm_apply]
    ext z
    exact (eval u z).trans (hu z)
  · rw [← he]
    exact ContinuousLinearMap.ext e.apply_symm_apply
  · rw [← he]
    exact ContinuousLinearMap.ext e.symm_apply_apply

end Coercive
end Curvature.Hilbert
