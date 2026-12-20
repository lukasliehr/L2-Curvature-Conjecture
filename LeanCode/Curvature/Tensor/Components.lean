import Curvature.Tensor.ChangeBasis
import Curvature.Tensor.Operations

/-!
# Components of tensor products and contractions

For every basis, the intrinsic operations agree with the array formulas of
Definition 10.11. This proves their independence of coordinate choices in
Lemma 10.12 (`st:geometry:tensor-operations`).
-/

open Module TensorProduct

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {r s r' s' : ℕ}

/-- Checking a linear identity on elementary tensors suffices, even if the
chosen frame or either group of slots is empty. -/
theorem induction (b : Basis ι ℝ V) (F : Tensor V r s) {P : Tensor V r s → Prop}
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (c : ℝ) a, P a → P (c • a))
    (elem : ∀ v w, P (elementary v w)) : P F := by
  rw [expansion b F]
  exact Finset.sum_induction _ P add zero fun I _ =>
    Finset.sum_induction _ P add zero fun J _ => smul _ _ (elem _ _)

theorem product_components (b : Basis ι ℝ V) (F : Tensor V r s) (G : Tensor V r' s')
    (I : Fin r → ι) (I' : Fin r' → ι) (J : Fin s → ι) (J' : Fin s' → ι) :
    components b (r + r') (s + s') (product F G) (Fin.append I I', Fin.append J J') =
      components b r s F (I, J) * components b r' s' G (I', J') := by
  induction F using induction b with
  | zero => simp [product]
  | add a a' ha ha' =>
    simp only [product, add_tmul, map_add, Pi.add_apply, add_mul] at *
    rw [ha, ha']
  | smul t a ha =>
    simp only [product, ← smul_tmul', map_smul, Pi.smul_apply, smul_eq_mul] at *
    rw [ha, mul_assoc]
  | elem v w =>
    induction G using induction b with
    | zero => simp [product]
    | add a a' ha ha' =>
      simp only [product, tmul_add, map_add, Pi.add_apply, mul_add] at *
      rw [ha, ha']
    | smul t a ha =>
      simp only [product, tmul_smul, map_smul, Pi.smul_apply, smul_eq_mul] at *
      rw [ha, mul_left_comm]
    | elem v' w' =>
      rw [product_elementary, components_elementary, components_elementary, components_elementary,
        Fin.prod_univ_add (a := r) (b := r'), Fin.prod_univ_add (a := s) (b := s')]
      simp only [Fin.append_left, Fin.append_right]
      exact mul_mul_mul_comm _ _ _ _

/-- The selected upper slot and lower slot receive the same summed index.
The remaining indices are retained in order. -/
theorem contract_components (b : Basis ι ℝ V) (F : Tensor V (r + 1) (s + 1))
    (i : Fin (r + 1)) (j : Fin (s + 1)) (I : Fin r → ι) (J : Fin s → ι) :
    components b r s (contract i j F) (I, J) =
      ∑ a, components b (r + 1) (s + 1) F
        (i.insertNth (α := fun _ => ι) a I, j.insertNth (α := fun _ => ι) a J) := by
  induction F using induction b with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, ha, ha']
  | smul t a ha => simp only [map_smul, Pi.smul_apply, ha, Finset.smul_sum]
  | elem v w =>
    rw [contract_elementary, map_smul, Pi.smul_apply, smul_eq_mul, components_elementary]
    rw [← evaluation_sum b (w j) (v i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [components_elementary, Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.comp_apply]
    ac_rfl

end Curvature.Tensor
