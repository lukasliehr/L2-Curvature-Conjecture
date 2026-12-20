import Curvature.Tensor.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor products and arbitrary contraction slots

Definitions and algebraic operations for 10.11–10.12. Splitting a prescribed
slot leaves the other positions in their original order. These operations
are defined before choosing any basis.
-/

open Module TensorProduct PiTensorProduct

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r s r' s' : ℕ}

/-- An isomorphism grouping like variances in a tensor product. -/
def groupFactors (V : Type*) [AddCommGroup V] [Module ℝ V] (r s r' s' : ℕ) :
    Tensor V r s ⊗[ℝ] Tensor V r' s' ≃ₗ[ℝ] Tensor V (r + r') (s + s') :=
  tensorTensorTensorComm ℝ _ _ _ _ ≪≫ₗ
    TensorProduct.congr TensorPower.mulEquiv TensorPower.mulEquiv

def product (F : Tensor V r s) (G : Tensor V r' s') : Tensor V (r + r') (s + s') :=
  groupFactors V r s r' s' (F ⊗ₜ[ℝ] G)

private theorem concatenate {n m : ℕ} (x : Fin n → V) (y : Fin m → V) :
    TensorPower.mulEquiv ((tprod ℝ x) ⊗ₜ[ℝ] (tprod ℝ y)) = tprod ℝ (Fin.append x y) :=
  TensorPower.tprod_mul_tprod ℝ x y

theorem product_elementary (v : Fin r → V) (w : Fin s → Dual ℝ V)
    (v' : Fin r' → V) (w' : Fin s' → Dual ℝ V) :
    product (elementary v w) (elementary v' w') =
      elementary (Fin.append v v') (Fin.append w w') := by
  simp only [product, groupFactors, elementary, LinearEquiv.trans_apply, tensorTensorTensorComm_tmul,
    TensorProduct.congr_tmul, concatenate]

/-- Pull a selected factor out of the tensor power. -/
def splitPower (V : Type*) [AddCommGroup V] [Module ℝ V] {n : ℕ} (i : Fin (n + 1)) :
    TensorPower ℝ (n + 1) V ≃ₗ[ℝ] V ⊗[ℝ] TensorPower ℝ n V :=
  let e : Fin (n + 1) ≃ Unit ⊕ Fin n :=
    (finSuccEquiv' i).trans ((Equiv.optionEquivSumPUnit _).trans (Equiv.sumComm _ _))
  PiTensorProduct.reindex ℝ (fun _ => V) e ≪≫ₗ
    (PiTensorProduct.tmulEquiv ℝ V).symm ≪≫ₗ
    TensorProduct.congr (PiTensorProduct.subsingletonEquiv ()) (LinearEquiv.refl ℝ _)

theorem splitPower_tprod {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → V) :
    splitPower V i (tprod ℝ v) = v i ⊗ₜ[ℝ] (tprod ℝ (v ∘ i.succAbove)) := by
  simp [splitPower, Function.comp_def]

/-- Remove the selected upper slot, exposing it on the left. -/
def splitUpper (V : Type*) [AddCommGroup V] [Module ℝ V] (i : Fin (r + 1)) (s : ℕ) :
    Tensor V (r + 1) s ≃ₗ[ℝ] V ⊗[ℝ] Tensor V r s :=
  TensorProduct.congr (splitPower V i) (LinearEquiv.refl ℝ _) ≪≫ₗ TensorProduct.assoc ℝ _ _ _

/-- Remove the selected lower slot, exposing it on the left. -/
def splitLower (V : Type*) [AddCommGroup V] [Module ℝ V] (r : ℕ) (j : Fin (s + 1)) :
    Tensor V r (s + 1) ≃ₗ[ℝ] Dual ℝ V ⊗[ℝ] Tensor V r s :=
  TensorProduct.congr (LinearEquiv.refl ℝ _) (splitPower (Dual ℝ V) j) ≪≫ₗ
    TensorProduct.leftComm ℝ _ _ _

theorem splitUpper_elementary (i : Fin (r + 1)) (v : Fin (r + 1) → V) (w : Fin s → Dual ℝ V) :
    splitUpper V i s (elementary v w) = v i ⊗ₜ[ℝ] elementary (v ∘ i.succAbove) w := by
  simp [splitUpper, elementary, splitPower_tprod]

theorem splitLower_elementary (j : Fin (s + 1)) (v : Fin r → V) (w : Fin (s + 1) → Dual ℝ V) :
    splitLower V r j (elementary v w) = w j ⊗ₜ[ℝ] elementary v (w ∘ j.succAbove) := by
  simp [splitLower, elementary, splitPower_tprod]

/-- Evaluate the selected covector on the selected vector, retaining the
other two groups of factors unchanged. -/
def contract (i : Fin (r + 1)) (j : Fin (s + 1)) :
    Tensor V (r + 1) (s + 1) →ₗ[ℝ] Tensor V r s :=
  (TensorProduct.lid ℝ _).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.lift (Module.Dual.eval ℝ V)) LinearMap.id ∘ₗ
    (TensorProduct.assoc ℝ V (Dual ℝ V) (Tensor V r s)).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (splitLower V r j).toLinearMap ∘ₗ
    (splitUpper V i (s + 1)).toLinearMap

theorem contract_elementary (i : Fin (r + 1)) (j : Fin (s + 1))
    (v : Fin (r + 1) → V) (w : Fin (s + 1) → Dual ℝ V) :
    contract i j (elementary v w) =
      w j (v i) • elementary (v ∘ i.succAbove) (w ∘ j.succAbove) := by
  simp [contract, splitUpper_elementary, splitLower_elementary]

end Curvature.Tensor
