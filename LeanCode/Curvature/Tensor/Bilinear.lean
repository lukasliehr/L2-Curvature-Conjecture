import Curvature.Tensor.Metric

/-!
# Bilinear forms and the inverse tensor

A metric and its inverse are tensors of opposite variance. The inverse tensor
is constructed on an arbitrary basis, and its evaluation shows that this
choice makes no difference.
-/

open Module TensorProduct

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- View the fibre used for covariant jets as an ordinary tensor power. -/
theorem covariant_apply [FiniteDimensional ℝ V] {s : ℕ} (F : Tensor V 0 s)
    (u : Fin 0 → Dual ℝ V) (w : Fin s → V) :
    covariantEquiv V s F w = evaluate u w F := by
  induction F using induction (finBasis ℝ V) with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | smul t a ha => simp [ha]
  | elem v a => simp

/-- An algebraic bilinear form as a covariant tensor. -/
def ofBilinear [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] Dual ℝ V) : Tensor V 0 2 :=
  (covariantEquiv V 2).symm <|
    (multilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => V) ℝ).symm
      ((MultilinearMap.ofSubsingletonₗ ℝ ℝ V ℝ (0 : Fin 1)).toLinearMap.comp L)

theorem ofBilinear_apply [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] Dual ℝ V)
    (u : Fin 0 → Dual ℝ V) (w : Fin 2 → V) :
    evaluate u w (ofBilinear L) = L (w 0) (w 1) := by
  rw [← covariant_apply, ofBilinear, LinearEquiv.apply_symm_apply]
  rfl

/-- Expand the inverse in one basis slot. The other vector is obtained by
raising the corresponding dual basis element. -/
def inverseTensor (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V) : Tensor V 2 0 :=
  ∑ i, elementary ![L.symm (b.dualBasis i), b i] Fin.elim0

theorem inverseTensor_apply (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (u : Fin 2 → Dual ℝ V) (w : Fin 0 → V) :
    evaluate u w (inverseTensor b L) = u 0 (L.symm (u 1)) := by
  unfold inverseTensor
  simp only [map_sum, evaluate_elementary, Fin.prod_univ_two, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.dualBasis_repr, mul_comm]
    using congrArg (fun l => u 0 (L.symm l)) (b.dualBasis.sum_repr (u 1))

theorem inverseTensor_independent (b : Basis ι ℝ V) (c : Basis κ ℝ V)
    (L : V ≃ₗ[ℝ] Dual ℝ V) : inverseTensor b L = inverseTensor c L := by
  apply (components b 2 0).injective
  funext p
  rw [components_eq_evaluate, components_eq_evaluate, inverseTensor_apply, inverseTensor_apply]

theorem inverseTensor_components (b : Basis ι ℝ V) (c : Basis κ ℝ V)
    (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (I : Fin 2 → κ) (J : Fin 0 → κ) :
    components c 2 0 (inverseTensor b L) (I, J) =
      (Matrix.of fun i j => L (c i) (c j))⁻¹ (I 0) (I 1) := by
  rw [components_eq_evaluate, inverseTensor_apply]
  exact inverse_entry c L hs _ _

end Curvature.Tensor
