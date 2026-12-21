import Curvature.Hilbert.Commuted.Op

/-!
# Bilinear evaluation of a fixed contraction

The two inputs of every term in `st:hilbert-b:commuted` are
arbitrary covariant tensors at the same point.
-/

open Module
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor Tensor.WeightedContractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {r s t : ℕ}

def permLinear (e : Fin s ≃ Fin t) : Tensor V 0 s →ₗ[ℝ] Tensor V 0 t where
  toFun := permute e.symm
  map_add' P Q := by
    apply (covariantEquiv V _).injective
    ext x
    simp only [map_add,add_apply,permute_apply]
  map_smul' c P := by
    apply (covariantEquiv V _).injective
    ext x
    simp only [map_smul,RingHom.id_apply,smul_apply,permute_apply]

def traceLinear (L : V ≃ₗ[ℝ] Dual ℝ V) : Tensor V 0 (t+1+1) →ₗ[ℝ] Tensor V 0 t :=
  (contract 0 0).comp ((lower L 0 (0 : Fin (t+1)).succ).symm.toLinearMap)

def productLinear : Tensor V 0 r →ₗ[ℝ] Tensor V 0 s →ₗ[ℝ] Tensor V 0 (r+s) :=
  (TensorProduct.mk ℝ _ _).compr₂ (groupFactors V 0 r 0 s).toLinearMap

theorem Op.linear (a : Op r s t) (L : V ≃ₗ[ℝ] Dual ℝ V) :
    ∃ B : Tensor V 0 r →ₗ[ℝ] Tensor V 0 s →ₗ[ℝ] Tensor V 0 t,
      ∀ P Q, B P Q = a.eval L P Q := by
  induction a with
  | tensor => exact ⟨productLinear,fun _ _ => rfl⟩
  | perm a e ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B.compr₂ (permLinear e),fun P Q => ?_⟩
    change permute e.symm (B P Q) = _
    rw [hB,Op.eval]
  | trace a ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B.compr₂ (traceLinear L),fun P Q => ?_⟩
    change tracePair L (B P Q) = _
    rw [hB,Op.eval]

end Curvature.Hilbert.Commuted
