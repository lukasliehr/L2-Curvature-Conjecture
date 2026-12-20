import Curvature.Tensor.Insert

/-!
# Scalar and one-form identifications

The tensor powers with no factors and with a single factor have canonical
identifications. The evaluation formulas also hold on the zero vector space.
-/

open Module TensorProduct

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def oneFormEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Tensor V 0 1 ≃ₗ[ℝ] Dual ℝ V :=
  TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0))
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) ≪≫ₗ TensorProduct.lid ℝ _

@[simp] theorem oneFormEquiv_elementary (v : Fin 0 → V) (w : Fin 1 → Dual ℝ V) :
    oneFormEquiv V (elementary v w) = w 0 := by
  simp [oneFormEquiv, elementary]

theorem scalarEquiv_apply [FiniteDimensional ℝ V] (F : Tensor V 0 0)
    (u : Fin 0 → Dual ℝ V) (z : Fin 0 → V) :
    scalarEquiv V F = evaluate u z F := by
  induction F using induction (finBasis ℝ V) with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul t a ha => simp only [map_smul, ha]
  | elem v a => simp

theorem scalar_component {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (F : Tensor V 0 0) (I J : Fin 0 → ι) :
    components b 0 0 F (I, J) = scalarEquiv V F := by
  letI := Module.Finite.of_basis b
  rw [components_eq_evaluate, ← scalarEquiv_apply]

theorem insert_oneForm [FiniteDimensional ℝ V] (v : V) (F : Tensor V 0 1) :
    scalarEquiv V (insert 0 v F) = oneFormEquiv V F v := by
  induction F using induction (finBasis ℝ V) with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul t a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | elem u w => simp [insert_elementary]

theorem oneForm_component {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (F : Tensor V 0 1) (I : Fin 0 → ι) (J : Fin 1 → ι) :
    components b 0 1 F (I, J) = oneFormEquiv V F (b (J 0)) := by
  letI := Module.Finite.of_basis b
  rw [← insert_oneForm, ← scalar_component b _ I (Fin.tail J), insert_basis, Fin.cons_self_tail]

end Curvature.Tensor
