import Curvature.Analysis.CompactParameter
import Mathlib.Analysis.Matrix.Normed

/-!
# Smooth inversion with the product norm on entries

Lemma 29.5 (`st:xb-031:matrix-inverse`). The earlier inverse theorem
uses a matrix algebra norm. We transfer it along the identity as a
finite-dimensional continuous linear equivalence between the two
normed spaces. The inverse remains the matrix nonsingular inverse.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Curvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section ProductNorm

open scoped Matrix.Norms.Elementwise

private def EntrywiseInverseSmooth (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ContDiffOn ℝ ∞ (fun A : Matrix ι ι ℝ => A⁻¹) {A | A.det ≠ 0}

private theorem inverse_via_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗ[ℝ] Matrix ι ι ℝ) (f : E → E)
    (he : ∀ x, e (f x) = (e x)⁻¹) (hf : ContDiffOn ℝ ∞ f {x | (e x).det ≠ 0}) :
    EntrywiseInverseSmooth ι := by
  let L := e.toContinuousLinearEquiv
  have hm : MapsTo L.symm {A | A.det ≠ 0} {x | (e x).det ≠ 0} := by
    intro A hA
    change (e (e.symm A)).det ≠ 0
    rwa [e.apply_symm_apply]
  refine (L.contDiff.comp_contDiffOn (hf.comp L.symm.contDiff.contDiffOn hm)).congr ?_
  intro A _
  change A⁻¹ = e (f (e.symm A))
  rw [he, e.apply_symm_apply]

end ProductNorm

open scoped Matrix.Norms.Operator in
private theorem entrywise_smooth (ι : Type*) [Fintype ι] [DecidableEq ι] :
    EntrywiseInverseSmooth ι :=
  inverse_via_equiv (LinearEquiv.refl ℝ (Matrix ι ι ℝ)) (fun A => A⁻¹) (fun _ => rfl)
    contDiffOn_matrix_inv

open scoped Matrix.Norms.Elementwise

theorem isOpen_det_ne_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsOpen {A : Matrix ι ι ℝ | A.det ≠ 0} :=
  isOpen_ne_fun continuous_id.matrix_det continuous_const

theorem contDiffOn_matrix_inv_elementwise :
    ContDiffOn ℝ ∞ (fun A : Matrix ι ι ℝ => A⁻¹) {A | A.det ≠ 0} :=
  entrywise_smooth ι

/-- **Lemma 29.5** (`st:xb-031:matrix-inverse`), including both inverse identities. -/
theorem matrix_inverse (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsOpen {A : Matrix ι ι ℝ | A.det ≠ 0} ∧
    ContDiffOn ℝ ∞ (fun A : Matrix ι ι ℝ => A⁻¹) {A | A.det ≠ 0} ∧
    ∀ A : Matrix ι ι ℝ, A.det ≠ 0 → A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 :=
  ⟨isOpen_det_ne_zero ι, contDiffOn_matrix_inv_elementwise, fun A h =>
    ⟨A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h), A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h)⟩⟩

end Curvature
