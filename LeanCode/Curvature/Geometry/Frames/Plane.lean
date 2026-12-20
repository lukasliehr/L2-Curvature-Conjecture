import Curvature.Measure.PolarJacobian

/-!
# Singular values and area distortion

The determinant statement in Lemma 90.12 (`st:xb-136:frames-jacobian`).
The spaces may differ. The two singular values have indices zero and
one, in the order of the eigenvalues of the positive operator `A* A`.
We use the intrinsic norm determinant, so an orientation choice never
enters the area change.
-/

open Module
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The area density in a parametrization is the norm determinant of
its derivative, including when it takes values in the ambient space. -/
theorem surfaceJacobian_eq_normDet {n : ℕ} (D : EuclideanSpace ℝ (Fin n) →L[ℝ] E) :
    surfaceJacobian D = D.toLinearMap.normDet := by
  have h := D.toLinearMap.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  change D.toLinearMap.normDet ^ 2 = _ at h
  rw [← Real.sqrt_sq D.toLinearMap.normDet_nonneg, h]
  rfl

theorem surfaceJacobian_pos {n : ℕ} {D : EuclideanSpace ℝ (Fin n) →L[ℝ] E}
    (hD : Function.Injective D) : 0 < surfaceJacobian D := by
  rw [surfaceJacobian_eq_normDet]
  exact lt_of_le_of_ne D.toLinearMap.normDet_nonneg
    (Ne.symm fun h => (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot.mpr hD))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- On the orthonormal eigenbasis of the normal operator, lengths are
the singular values, with multiplicity. -/
theorem norm_eigenvector_image (D : E →ₗ[ℝ] F) {n : ℕ}
    (hdim : finrank ℝ E = n) (i : Fin n) :
    ‖D (D.isSymmetric_adjoint_comp_self.eigenvectorBasis hdim i)‖ = D.singularValues i := by
  let e := D.isSymmetric_adjoint_comp_self.eigenvectorBasis hdim
  have h : LinearMap.adjoint D (D (e i)) = (D.singularValues i ^ 2) • e i := by
    rw [D.sq_singularValues_fin hdim]
    exact D.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hdim i
  apply (sq_eq_sq₀ (norm_nonneg _) (D.singularValues_nonneg i)).mp
  change ‖D (e i)‖ ^ 2 = D.singularValues i ^ 2
  rw [← real_inner_self_eq_norm_sq, ← D.adjoint_inner_left, h,
    real_inner_smul_left, e.inner_eq_one, mul_one]

/-- Length bounds on vectors bound each singular value in the domain's dimension. -/
theorem singularValue_bounds (D : E →ₗ[ℝ] F) {n : ℕ} (hdim : finrank ℝ E = n)
    {c C : ℝ} (hb : ∀ v, c * ‖v‖ ≤ ‖D v‖ ∧ ‖D v‖ ≤ C * ‖v‖) (i : Fin n) :
    D.singularValues i ∈ Set.Icc c C := by
  have h := hb (D.isSymmetric_adjoint_comp_self.eigenvectorBasis hdim i)
  rwa [norm_eigenvector_image, OrthonormalBasis.norm_eq_one, mul_one, mul_one] at h

theorem plane_normDet (D : E →ₗ[ℝ] F) (hdim : finrank ℝ E = 2) :
    D.normDet = D.singularValues 0 * D.singularValues 1 := by
  rw [D.normDet_eq_prod_singularValues, hdim, Finset.prod_range_succ, Finset.prod_range_one]

/-- **Lemma 90.12** (`st:xb-136:frames-jacobian`), the absolute determinant
in any two orthonormal bases and the strictly positive square roots. -/
theorem plane_determinant (D : E ≃ₗ[ℝ] F) (b : OrthonormalBasis (Fin 2) ℝ E)
    (b' : OrthonormalBasis (Fin 2) ℝ F) :
    |(D.toLinearMap.toMatrix b.toBasis b'.toBasis).det| =
      D.toLinearMap.singularValues 0 * D.toLinearMap.singularValues 1 ∧
    ∀ i : Fin 2, 0 < D.toLinearMap.singularValues i ∧
      D.toLinearMap.singularValues i =
        Real.sqrt (D.toLinearMap.isSymmetric_adjoint_comp_self.eigenvalues
          ((finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin 2)) i) := by
  have hd := (finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin 2)
  constructor
  · rw [← Real.norm_eq_abs, ← D.toLinearMap.normDet_eq_norm_det_toMatrix b b',
      plane_normDet _ hd]
  · intro i
    exact ⟨D.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp
      D.injective i (hd.symm ▸ i.isLt), D.toLinearMap.singularValues_fin hd i⟩

/-- Two-sided bounds for the plane Jacobian, in the form used under
the change of angular variables in Lemma 90.30. -/
theorem plane_normDet_bounds (D : E →ₗ[ℝ] F) (hdim : finrank ℝ E = 2)
    {c C : ℝ} (hc : 0 < c) (hb : ∀ v, c * ‖v‖ ≤ ‖D v‖ ∧ ‖D v‖ ≤ C * ‖v‖) :
    c ^ 2 ≤ D.normDet ∧ D.normDet ≤ C ^ 2 := by
  have h₀ : D.singularValues 0 ∈ Set.Icc c C := singularValue_bounds D hdim hb 0
  have h₁ : D.singularValues 1 ∈ Set.Icc c C := singularValue_bounds D hdim hb 1
  rw [plane_normDet D hdim, sq, sq]
  exact ⟨mul_le_mul h₀.1 h₁.1 hc.le (D.singularValues_nonneg 0),
    mul_le_mul h₀.2 h₁.2 (D.singularValues_nonneg 1) ((D.singularValues_nonneg 0).trans h₀.2)⟩

end Curvature
