import Curvature.Tensor.Components

/-!
# Inserting a vector in a lower slot

Keep the order of every unused slot. In particular slot zero of the covariant
derivative is the direction in which the field is differentiated.
-/

open Module TensorProduct

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ}

def insert (j : Fin (s + 1)) (v : V) :
    Tensor V r (s + 1) →ₗ[ℝ] Tensor V r s :=
  (TensorProduct.lid ℝ _).toLinearMap ∘ₗ
    TensorProduct.map (Module.Dual.eval ℝ V v) LinearMap.id ∘ₗ (splitLower V r j).toLinearMap

theorem insert_elementary (j : Fin (s + 1)) (v : V)
    (u : Fin r → V) (w : Fin (s + 1) → Dual ℝ V) :
    insert j v (elementary u w) = w j v • elementary u (w ∘ j.succAbove) := by
  simp [insert, splitLower_elementary]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem insert_components (b : Basis ι ℝ V) (F : Tensor V r (s + 1))
    (j : Fin (s + 1)) (v : V) (I : Fin r → ι) (J : Fin s → ι) :
    components b r s (insert j v F) (I, J) =
      ∑ a, b.dualBasis a v * components b r (s + 1) F
        (I, j.insertNth (α := fun _ => ι) a J) := by
  induction F using induction b with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, ha']
  | smul t a ha =>
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | elem u w =>
    rw [insert_elementary, map_smul, Pi.smul_apply, smul_eq_mul, components_elementary,
      ← evaluation_sum b (w j) v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [components_elementary, Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.comp_apply]
    ac_rfl

theorem insert_first (b : Basis ι ℝ V) (F : Tensor V r (s + 1)) (v : V)
    (I : Fin r → ι) (J : Fin s → ι) :
    components b r s (insert 0 v F) (I, J) =
      ∑ a, b.dualBasis a v * components b r (s + 1) F (I, Fin.cons a J) := by
  simp only [insert_components, Fin.insertNth_zero']

theorem insert_basis (b : Basis ι ℝ V) (F : Tensor V r (s + 1)) (a : ι)
    (I : Fin r → ι) (J : Fin s → ι) :
    components b r s (insert 0 (b a) F) (I, J) =
      components b r (s + 1) F (I, Fin.cons a J) := by
  simp [insert_first, Finsupp.single_apply]

/-- Equality in every direction identifies the tensor, including when there
is no possible basis index. -/
theorem ext_insert (b : Basis ι ℝ V) {F G : Tensor V r (s + 1)}
    (h : ∀ v, insert 0 v F = insert 0 v G) : F = G := by
  apply (components b r (s + 1)).injective
  funext p
  obtain ⟨I, J⟩ := p
  have he := congrArg (fun T => components b r s T (I, Fin.tail J)) (h (b (J 0)))
  simpa only [insert_basis, Fin.cons_self_tail] using he

end Curvature.Tensor
