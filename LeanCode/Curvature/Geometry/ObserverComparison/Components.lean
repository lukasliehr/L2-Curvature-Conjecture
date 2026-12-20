import Curvature.Geometry.ObserverTensor

/-!
# Products, signed lowering, and contraction in a component square sum

Part (2) of `sc:geometry:observer-norm`. All slots are explicit. The
reindexings are bijections, and in a contraction the diagonal entries
are included in the full square sum before applying Cauchy–Schwarz.
-/

open Module

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {r s r' s' : ℕ}

def squareSum (b : Basis ι ℝ V) (F : Tensor V r s) : ℝ :=
  ∑ i, (components b r s F i) ^ 2

theorem squareSum_product (b : Basis ι ℝ V) (F : Tensor V r s) (G : Tensor V r' s') :
    squareSum b (product F G) = squareSum b F * squareSum b G := by
  let e : (Index ι r s × Index ι r' s') ≃ Index ι (r+r') (s+s') :=
    (Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Fin.appendEquiv r r') (Fin.appendEquiv s s'))
  unfold squareSum
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  change (components b _ _ (product F G)
    (Fin.append I.1 J.1, Fin.append I.2 J.2)) ^ 2 = _
  rw [product_components, mul_pow]

/-- Insert the selected coordinate as an arbitrary upper slot. -/
def upperIndex (ι : Type*) (i : Fin (r + 1)) (s : ℕ) :
    ι × Index ι r s ≃ Index ι (r + 1) s :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Fin.insertNthEquiv (fun _ => ι) i) (Equiv.refl _))

/-- Insert the selected coordinate as an arbitrary lower slot. -/
def lowerIndex (ι : Type*) (r : ℕ) (j : Fin (s + 1)) :
    ι × Index ι r s ≃ Index ι r (s + 1) :=
  (Equiv.prodComm _ _).trans ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => ι) j))))

theorem squareSum_lower (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (hs : ∀ u v, L u v = L v u) {ε : ι → ℝ}
    (hd : ∀ i j, L (b i) (b j) = if i = j then ε i else 0)
    (hε : ∀ i, ε i ^ 2 = 1) (i : Fin (r + 1)) (j : Fin (s + 1))
    (F : Tensor V (r + 1) s) :
    squareSum b (lower L i j F) = squareSum b F := by
  unfold squareSum
  rw [← Equiv.sum_comp (lowerIndex ι r j), ← Equiv.sum_comp (upperIndex ι i s)]
  refine Finset.sum_congr rfl ?_
  rintro ⟨k, I, J⟩ _
  change (components b _ _ (lower L i j F) (I, j.insertNth (α := fun _ => ι) k J)) ^ 2 =
    (components b _ _ F (i.insertNth (α := fun _ => ι) k I, J)) ^ 2
  rw [lower_components b L hs]
  simp only [hd, ite_mul, zero_mul, Fintype.sum_ite_eq, mul_pow, hε, one_mul]

theorem squareSum_contract (b : Basis ι ℝ V) (i : Fin (r + 1)) (j : Fin (s + 1))
    (F : Tensor V (r+1) (s+1)) :
    squareSum b (contract i j F) ≤ (Fintype.card ι : ℝ) * squareSum b F := by
  let e : (Index ι r s × ι × ι) ≃ Index ι (r + 1) (s + 1) :=
    (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr
      ((Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => ι) i))
      ((Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => ι) j)))
  unfold squareSum
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type (α₁ := Index ι r s) (α₂ := ι × ι), Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  rintro ⟨I, J⟩ _
  let f (a c : ι) := components b _ _ F (i.insertNth (α := fun _ => ι) a I,
    j.insertNth (α := fun _ => ι) c J)
  rw [contract_components, Fintype.sum_prod_type]
  change (∑ a, f a a) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ a, ∑ c, f a c ^ 2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun a => f a a)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity))
  exact Finset.single_le_sum (f := fun c => f a c ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

end Curvature.Tensor
