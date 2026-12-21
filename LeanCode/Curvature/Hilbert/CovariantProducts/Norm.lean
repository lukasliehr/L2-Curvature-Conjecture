import Curvature.Hilbert.CovariantProducts.Cross

/-!
# The norm-one estimate for cross contractions

In an orthonormal basis the contracted entries are a scalar
product in the common paired variables. The free variables on
the two sides are independent. Inserting a derivative on either
side preserves the same bound, with no loss in dimension.
-/

open Module
noncomputable section

namespace Curvature.Hilbert.CovariantProducts
open Tensor Commuted

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {r s t a b d : ℕ} (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (e : Basis (Fin 3) ℝ V) (he : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)

def Contractive (A : Op r s t) : Prop :=
  ∀ P Q, metricNorm L (A.eval L P Q) ≤ metricNorm L P * metricNorm L Q

include he

omit [FiniteDimensional ℝ V] in
theorem norm_sq (P : Tensor V 0 r) : metricNorm L P ^ 2 =
    ∑ I : Fin r → Fin 3, components e 0 r P (Fin.elim0,I) ^ 2 := by
  rw [metricNorm,metricPair_ortho he,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  simp only [← sq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [FiniteDimensional ℝ V] in
theorem norm_slices (P : Tensor V 0 (r+1)) :
    metricNorm L P ^ 2 = ∑ i, metricNorm L (Tensor.insert 0 (e i) P) ^ 2 := by
  rw [norm_sq L e he,DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq L e he]
  exact Finset.sum_congr rfl fun _ _ => by rw [insert_basis]

omit [FiniteDimensional ℝ V] in
theorem norm_split (P : Tensor V 0 r) (u : Fin r ≃ Fin d ⊕ Fin a) :
    metricNorm L P ^ 2 = ∑ J : Fin a → Fin 3, ∑ I : Fin d → Fin 3,
      components e 0 r P (Fin.elim0,Cross.join u I J) ^ 2 := by
  rw [norm_sq L e he,← (Cross.merge u (Fin 3)).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Cross.merge_apply]

include hs

theorem Cross.contractive (c : Cross r s t d a b) : Contractive L c.op := by
  intro P Q
  apply le_of_sq_le_sq _ (show 0 ≤ metricNorm L P * metricNorm L Q from
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,norm_split L e he P c.first,norm_split L e he Q c.second,
    norm_sq L e he,← (Cross.merge c.order.symm (Fin 3)).sum_comp,
    Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  have h₁ : (fun i => Cross.merge c.order.symm (Fin 3) (I,J) (c.order (.inl i))) = I := by
    funext i
    rw [Cross.merge_apply,Cross.join,Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  have h₂ : (fun i => Cross.merge c.order.symm (Fin 3) (I,J) (c.order (.inr i))) = J := by
    funext i
    rw [Cross.merge_apply,Cross.join,Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  rw [c.components_formula L hs e he,h₁,h₂]
  exact Finset.sum_mul_sq_le_sq_mul_sq ..

theorem Contractive.left {A : Op r s t} (h : Contractive L A) : Contractive L A.left := by
  intro P Q
  apply le_of_sq_le_sq _ (show 0 ≤ metricNorm L P * metricNorm L Q from
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,norm_slices L e he,norm_slices L e he P,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [A.insert_left L e hs]
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h _ _) 2).trans_eq (mul_pow ..)

theorem Contractive.right {A : Op r s t} (h : Contractive L A) : Contractive L A.right := by
  intro P Q
  apply le_of_sq_le_sq _ (show 0 ≤ metricNorm L P * metricNorm L Q from
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,norm_slices L e he,norm_slices L e he Q,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [A.insert_right L e hs]
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h _ _) 2).trans_eq (mul_pow ..)

end Curvature.Hilbert.CovariantProducts
