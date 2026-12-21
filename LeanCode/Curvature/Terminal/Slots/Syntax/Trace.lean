import Curvature.Terminal.Slots.Syntax.Product

/-!
# Reindexing and contracting arbitrary expressions

The rank permutation acts only on free positions. A head contraction
moves two of those positions to a new pair, leaving all earlier pairs
and their coefficients unchanged.
-/

open Module
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions

variable {s t m n w v : ℕ}

namespace Layout

abbrev redirect (a : Term s w) (π : Fin s ≃ Fin t) : Term t w where
  coefficient := a.coefficient
  factors := a.factors
  weight_eq := a.weight_eq
  pairs := a.pairs
  layout := (positions a.pairs t).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) π.symm)).trans a.slots)

theorem redirect_labels (a : Term s w) (π : Fin s ≃ Fin t) (P : Fin a.pairs → Spatial × Spatial)
    (J : Fin t → Spatial) :
    (redirect a π).labels P J = a.labels P (J ∘ π) := by
  funext i
  obtain ⟨r,rfl⟩ := a.slots.surjective i
  have he : a.slots r =
      (redirect a π).slots (Sum.map id (Sum.map id π) r) := by
    change a.slots r = a.slots ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) π.symm))
      ((positions a.pairs t).symm (positions a.pairs t (Sum.map id (Sum.map id π) r))))
    rw [Equiv.symm_apply_apply]
    apply congrArg
    rcases r with r|r|r <;> simp
  conv_lhs => rw [he]
  rcases r with r|r|r
  · exact ((redirect a π).labels_left P J r).trans (a.labels_left P _ r).symm
  · exact ((redirect a π).labels_right P J r).trans (a.labels_right P _ r).symm
  · exact ((redirect a π).labels_free P J (π r)).trans (a.labels_free P (J ∘ π) r).symm

theorem redirect_eval (A : Inputs) (a : Term s w) (π : Fin s ≃ Fin t) (J : Fin t → Spatial) :
    evaluate A (redirect a π) J = evaluate A a (J ∘ π) := by
  rw [evaluate,evaluate]
  refine congrArg (a.coefficient * ·) (Finset.sum_congr rfl fun P _ => ?_)
  rw [redirect_labels]

def addPair (m s : ℕ) : Roles (m+1) s ≃ Roles m (s+2) where
  toFun := Sum.elim (Fin.cases (.inr (.inr 0)) Sum.inl)
    (Sum.elim (Fin.cases (.inr (.inr (0 : Fin (s+1)).succ)) (fun i => .inr (.inl i)))
      (fun i => .inr (.inr i.succ.succ)))
  invFun := Sum.elim (fun i => .inl i.succ)
    (Sum.elim (fun i => .inr (.inl i.succ))
      (Fin.cases (.inl 0) (Fin.cases (.inr (.inl 0)) (fun i => .inr (.inr i)))))
  left_inv r := by
    rcases r with r|r|r
    · cases r using Fin.cases <;> rfl
    · cases r using Fin.cases <;> rfl
    · simp
  right_inv r := by
    rcases r with r|r|r
    · simp
    · simp
    · cases r using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl

abbrev contract (a : Term (s+2) w) : Term s w where
  coefficient := a.coefficient
  factors := a.factors
  weight_eq := a.weight_eq
  pairs := a.pairs + 1
  layout := (positions (a.pairs+1) s).symm.trans ((addPair a.pairs s).trans a.slots)

theorem contract_labels (a : Term (s+2) w) (P : Fin a.pairs → Spatial)
    (x : Spatial) (J : Fin s → Spatial) :
    (contract a).labels (fun i => (Fin.cons x P i,Fin.cons x P i)) J =
      a.labels (fun i => (P i,P i)) (Fin.cons x (Fin.cons x J)) := by
  funext i
  obtain ⟨r,rfl⟩ := (contract a).slots.surjective i
  have he : (contract a).slots r = a.slots (addPair a.pairs s r) := by
    change a.slots (addPair a.pairs s ((positions (a.pairs+1) s).symm
      (positions (a.pairs+1) s r))) = _
    rw [Equiv.symm_apply_apply]
  conv_rhs => rw [he]
  rcases r with r|r|r
  · cases r using Fin.cases with
    | zero => erw [Term.labels_left]; exact (a.labels_free (fun i => (P i,P i)) (Fin.cons x (Fin.cons x J)) 0).symm
    | succ i => erw [Term.labels_left]; exact (a.labels_left (fun i => (P i,P i)) (Fin.cons x (Fin.cons x J)) i).symm
  · cases r using Fin.cases with
    | zero => erw [Term.labels_right]; exact (a.labels_free (fun i => (P i,P i)) (Fin.cons x (Fin.cons x J)) (0 : Fin (s+1)).succ).symm
    | succ i => erw [Term.labels_right]; exact (a.labels_right (fun i => (P i,P i)) (Fin.cons x (Fin.cons x J)) i).symm
  · erw [Term.labels_free]
    exact (a.labels_free (fun i => (P i,P i)) (Fin.cons x (Fin.cons x J)) r.succ.succ).symm

theorem contract_eval (A : Inputs) (a : Term (s+2) w) (J : Fin s → Spatial) :
    evaluate A (contract a) J = ∑ x, evaluate A a (Fin.cons x (Fin.cons x J)) := by
  rw [evaluate]
  change a.coefficient * (∑ P : Fin (a.pairs+1) → Spatial, _) = _
  rw [DivCurl.sum_tuples_succ,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [evaluate]
  refine congrArg (a.coefficient * ·) (Finset.sum_congr rfl fun P _ => ?_)
  rw [contract_labels]

end Layout
end Curvature.Terminal.Slots
