import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.TensorPower.Pairing
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Mixed tensor fibres

Definition 10.11 (`st:geometry:tensors-def`). The upper group of factors
comes first. We use mathlib's indexed tensor powers and prove the coordinate
and evaluation rules directly. No norm on the tangent fibre is required.
-/

open Module TensorProduct PiTensorProduct

noncomputable section

namespace Curvature

/-- Type `(r,s)` at a point with tangent space `V`. -/
abbrev Tensor (V : Type*) [AddCommGroup V] [Module ℝ V] (r s : ℕ) :=
  TensorPower ℝ r V ⊗[ℝ] TensorPower ℝ s (Dual ℝ V)

namespace Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ}

/-- An elementary tensor with vectors first and covectors second. -/
def elementary (v : Fin r → V) (w : Fin s → Dual ℝ V) : Tensor V r s :=
  (tprod ℝ v) ⊗ₜ[ℝ] (tprod ℝ w)

/-- The evaluation is canonical, with no choice of basis. -/
def evaluate (u : Fin r → Dual ℝ V) (z : Fin s → V) : Dual ℝ (Tensor V r s) :=
  (TensorProduct.lid ℝ ℝ).toLinearMap.comp
    (TensorProduct.map (TensorPower.pairingDual ℝ V r (tprod ℝ u))
      ((TensorPower.pairingDual ℝ V s).flip (tprod ℝ z)))

@[simp] theorem evaluate_elementary (u : Fin r → Dual ℝ V) (z : Fin s → V)
    (v : Fin r → V) (w : Fin s → Dual ℝ V) :
    evaluate u z (elementary v w) = (∏ i, u i (v i)) * ∏ j, w j (z j) := by
  simp [evaluate, elementary]

/-- A multilinear form is the same thing as a purely covariant tensor.
This is the bridge from the continuous forms used for geometric jets. -/
def covariantEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (s : ℕ) : Tensor V 0 s ≃ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin s => V) ℝ :=
  TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0)) (LinearEquiv.refl ℝ _) ≪≫ₗ
    TensorProduct.lid ℝ _ ≪≫ₗ PiTensorProduct.dualDistribEquiv ≪≫ₗ
    PiTensorProduct.lift.symm

@[simp] theorem covariantEquiv_elementary [FiniteDimensional ℝ V]
    (v : Fin 0 → V) (w : Fin s → Dual ℝ V) (z : Fin s → V) :
    covariantEquiv V s (elementary v w) z = ∏ j, w j (z j) := by
  simp [covariantEquiv, elementary]
  rw [Subsingleton.elim (Fintype.ofFinite (Fin s)) (Fin.fintype s)]

/-- The empty tensor powers reduce to the scalar field. -/
def scalarEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] : Tensor V 0 0 ≃ₗ[ℝ] ℝ :=
  TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0))
    (PiTensorProduct.isEmptyEquiv (Fin 0)) ≪≫ₗ TensorProduct.lid ℝ ℝ

@[simp] theorem scalarEquiv_elementary (v : Fin 0 → V) (w : Fin 0 → Dual ℝ V) :
    scalarEquiv V (elementary v w) = 1 := by simp [scalarEquiv, elementary]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Index (ι : Type*) (r s : ℕ) := (Fin r → ι) × (Fin s → ι)

/-- The basis induced by the frame `b`, including rank zero. -/
def basis (b : Basis ι ℝ V) (r s : ℕ) : Basis (Index ι r s) ℝ (Tensor V r s) :=
  (Basis.piTensorProduct fun _ : Fin r => b).tensorProduct
    (Basis.piTensorProduct fun _ : Fin s => b.dualBasis)

@[simp] theorem basis_apply (b : Basis ι ℝ V) (I : Fin r → ι) (J : Fin s → ι) :
    basis b r s (I, J) = elementary (b ∘ I) (b.dualBasis ∘ J) := by
  simp [basis, elementary, Function.comp_def]

/-- Coordinates are a linear equivalence with *all* component arrays. -/
def components (b : Basis ι ℝ V) (r s : ℕ) : Tensor V r s ≃ₗ[ℝ] (Index ι r s → ℝ) :=
  (basis b r s).equivFun

theorem components_elementary (b : Basis ι ℝ V) (v : Fin r → V) (w : Fin s → Dual ℝ V)
    (I : Fin r → ι) (J : Fin s → ι) :
    components b r s (elementary v w) (I, J) =
      (∏ i, b.dualBasis (I i) (v i)) * ∏ j, w j (b (J j)) := by
  simp only [components, Module.Basis.equivFun_apply, elementary, basis,
    Module.Basis.tensorProduct_repr_tmul_apply, Basis.piTensorProduct_repr_tprod_apply,
    Module.Basis.dualBasis_repr, Module.Basis.dualBasis_apply, smul_eq_mul, mul_comm]

theorem components_eq_evaluate (b : Basis ι ℝ V) (F : Tensor V r s)
    (I : Fin r → ι) (J : Fin s → ι) :
    components b r s F (I, J) = evaluate (b.dualBasis ∘ I) (b ∘ J) F := by
  let L : Tensor V r s →ₗ[ℝ] ℝ := ((basis b r s).coord (I, J))
  have eq : L = evaluate (b.dualBasis ∘ I) (b ∘ J) := by
    refine (basis b r s).ext ?_
    rintro ⟨i, j⟩
    rw [basis_apply]
    exact (components_elementary b _ _ I J).trans (evaluate_elementary _ _ _ _).symm
  exact DFunLike.congr_fun eq F

theorem expansion (b : Basis ι ℝ V) (F : Tensor V r s) :
    F = ∑ I : Fin r → ι, ∑ J : Fin s → ι,
      components b r s F (I, J) • elementary (b ∘ I) (b.dualBasis ∘ J) := by
  have he := (components b r s).symm_apply_apply F
  unfold components at he
  rw [Module.Basis.equivFun_symm_apply, Fintype.sum_prod_type] at he
  simp only [basis_apply] at he
  exact he.symm

/-- If the model has dimension zero a positive-rank tensor has no entries. -/
theorem eq_zero_of_empty [IsEmpty ι] (b : Basis ι ℝ V) (h : 0 < r + s) (F : Tensor V r s) :
    F = 0 := by
  apply (components b r s).injective
  funext p
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exact isEmptyElim (p.2 ⟨0, by omega⟩)
  · exact isEmptyElim (p.1 ⟨0, hr⟩)

end Tensor
end Curvature
