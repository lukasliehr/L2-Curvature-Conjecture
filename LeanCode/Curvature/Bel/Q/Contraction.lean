import Curvature.Bel.Conventions.Dual
import Curvature.Bel.Q.Frame

/-!
# Bel–Robinson contraction

The first pair of slots of the input of `applyPair` must be the two
summation indices. On output, restore the alternating order of the four
free slots. The coordinate formula works in a general ordered basis.
-/

open Module
noncomputable section

namespace Curvature.Bel

open Tensor Tensor.WeightedContractions

private def reorder : Equiv.Perm Slot where
  toFun := ![1,3,0,2]
  invFun := ![2,0,3,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V}

def cross (L : V ≃ₗ[ℝ] Dual ℝ V) (F G : Tensor V 0 4) : Tensor V 0 4 :=
  permute reorder.symm (applyPair (raiseLastPair L (permute (Equiv.swap 1 2) G))
    (permute reorder F))

theorem cross_entries (b : Basis Slot ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (F G : Tensor V 0 4) (a e c d : Slot) :
    entries b (cross L F G) a e c d =
      ∑ i, ∑ j, components b 2 2 (raiseLastPair L (permute (Equiv.swap 1 2) G))
        (![i,j],![e,d]) * entries b F a i c j := by
  rw [cross,entries_permute]
  change components b 0 4 (applyPair _ _) (Fin.elim0,![e,d,a,c]) = _
  have ht (i j : Slot) : ![i,j,a,c] = Fin.cons i (Fin.cons j ![a,c]) := by
    funext k; fin_cases k <;> rfl
  rw [ht,applyPair_components]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← ht]
  exact congrArg (_ * ·) (entries_permute b reorder F i j a c)

theorem cross_coordinates (b : Basis Slot ℝ V) (hs : ∀ x y, L x y = L y x)
    (F G : Tensor V 0 4) (a e c d : Slot) :
    let g := (Matrix.of fun p q => L (b p) (b q))⁻¹
    entries b (cross L F G) a e c d =
      ∑ i, ∑ j, entries b F a i c j *
        (∑ p, g i p * ∑ q, g j q * entries b G e p d q) := by
  rw [cross_entries]
  dsimp only
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,raiseLastPair_components b hs]
  simp only [entries_permute]
  rfl

theorem cross_frame (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (F G : Tensor V 0 4) :
    entries b (cross L F G) = part (entries b F) (entries b G) := by
  funext a e c d
  rw [cross_entries]
  simp only [raiseLastPair_frame hb,entries_permute]
  rfl

private theorem reorder_add {r : ℕ} (σ : Equiv.Perm (Fin r)) (F G : Tensor V 0 r) :
    permute σ (F + G) = permute σ F + permute σ G := by
  apply (covariantEquiv V r).injective
  ext v
  simp only [permute_apply, map_add, add_apply]

theorem cross_add (L : V ≃ₗ[ℝ] Dual ℝ V) (F G K : Tensor V 0 4) :
    cross L (F + G) K = cross L F K + cross L G K ∧
    cross L K (F + G) = cross L K F + cross L K G := by
  simp only [cross,applyPair,raiseLastPair,product,reorder_add,TensorProduct.add_tmul,
    TensorProduct.tmul_add,map_add,and_self]

theorem cross_neg (L : V ≃ₗ[ℝ] Dual ℝ V) (F G : Tensor V 0 4) :
    cross L (-F) G = -cross L F G ∧ cross L F (-G) = -cross L F G := by
  exact ⟨map_neg (AddMonoidHom.mk' (fun X => cross L X G)
    (fun X Y => (cross_add L X Y G).1)) F,
    map_neg (AddMonoidHom.mk' (fun X => cross L F X)
      (fun X Y => (cross_add L X Y F).2)) G⟩

theorem leftDual_add (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (F G : Tensor V 0 4) :
    leftDual L o (F + G) = leftDual L o F + leftDual L o G := by
  simp only [leftDual,applyPair,product,reorder_add,TensorProduct.add_tmul,map_add,smul_add]

theorem leftDual_neg (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (F : Tensor V 0 4) : leftDual L o (-F) = -leftDual L o F := by
  have hz : leftDual L o (0 : Tensor V 0 4) = 0 := by
    have h := leftDual_add L o 0 0
    rw [zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  apply eq_neg_of_add_eq_zero_left
  rw [← leftDual_add,neg_add_cancel,hz]

end Curvature.Bel
