import Curvature.Terminal.Slots.OrderZero.Value

/-!
# Products of spatial contraction terms

Pair lists and free labels are each concatenated in their inherited
order. The combined layout first routes every role to its old list,
then puts the two factor lists next to each other.
-/

open Module
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions

variable {s t m n w v : ℕ}

namespace Layout

abbrev Roles (m s : ℕ) := Fin m ⊕ Fin m ⊕ Fin s

def split (m n s t : ℕ) :
    Roles (m+n) (s+t) ≃ Roles m s ⊕ Roles n t :=
  (Equiv.sumCongr finSumFinEquiv.symm
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumSumSumComm _ _ _ _)).trans
      (Equiv.sumSumSumComm _ _ _ _))

def first (n t : ℕ) : Roles m s → Roles (m+n) (s+t) :=
  Sum.map (Fin.castAdd n) (Sum.map (Fin.castAdd n) (Fin.castAdd t))

def last (m s : ℕ) : Roles n t → Roles (m+n) (s+t) :=
  Sum.map (Fin.natAdd m) (Sum.map (Fin.natAdd m) (Fin.natAdd s))

theorem split_first (i : Roles m s) : (split m n s t) (first n t i) = .inl i := by
  apply (Equiv.apply_eq_iff_eq_symm_apply _).mpr
  rcases i with i|i|i <;> rfl

theorem split_last (i : Roles n t) : (split m n s t) (last m s i) = .inr i := by
  apply (Equiv.apply_eq_iff_eq_symm_apply _).mpr
  rcases i with i|i|i <;> rfl

theorem arity_append (a b : List Factor) : arity (a ++ b) = arity a + arity b := by
  simp [arity]

def join (a b : List Factor) : Fin (arity a) ⊕ Fin (arity b) ≃ Fin (arity (a ++ b)) :=
  finSumFinEquiv.trans (finCongr (arity_append a b).symm)

def fst (a b : List Factor) (i : Fin (arity a)) := join a b (.inl i)
def snd (a b : List Factor) (i : Fin (arity b)) := join a b (.inr i)

theorem factors_append (A : Inputs) (a b : List Factor) (J : Fin (arity (a++b)) → Spatial) :
    factors A (a++b) J = factors A a (J ∘ fst a b) * factors A b (J ∘ snd a b) := by
  induction a with
  | nil =>
    have he : J ∘ snd [] b = J := by
      funext i
      exact congrArg J (Fin.ext (Nat.zero_add _))
    rw [he,factors,one_mul]
    rfl
  | cons h a ih =>
    change factors A (h::(a++b)) J = _
    rw [factors,ih,factors,mul_assoc]
    refine congrArg₂ (· * ·) (congrArg (A h) ?_) (congrArg₂ (· * ·)
      (congrArg (factors A a) ?_) (congrArg (factors A b) ?_))
    · funext i; rfl
    · funext i; rfl
    · funext i
      exact congrArg J (Fin.ext (Nat.add_assoc h.rank (arity a) i.val).symm)

abbrev combine (a : Term s w) (b : Term t v) : Term (s+t) (w+v) where
  coefficient := a.coefficient * b.coefficient
  factors := a.factors ++ b.factors
  weight_eq := by simp only [List.map_append,List.sum_append,a.weight_eq,b.weight_eq]
  pairs := a.pairs + b.pairs
  layout := (positions (a.pairs+b.pairs) (s+t)).symm.trans
    ((split a.pairs b.pairs s t).trans
      ((Equiv.sumCongr a.slots b.slots).trans (join a.factors b.factors)))

variable (a : Term s w) (b : Term t v)

theorem combine_first (i : Roles a.pairs s) :
    (combine a b).slots (first b.pairs t i) = fst a.factors b.factors (a.slots i) := by
  change join a.factors b.factors ((Equiv.sumCongr a.slots b.slots) (split a.pairs b.pairs s t
    ((positions (a.pairs+b.pairs) (s+t)).symm
      (positions (a.pairs+b.pairs) (s+t) (first b.pairs t i))))) = _
  rw [Equiv.symm_apply_apply,split_first]
  rfl

theorem combine_last (i : Roles b.pairs t) :
    (combine a b).slots (last a.pairs s i) = snd a.factors b.factors (b.slots i) := by
  change join a.factors b.factors ((Equiv.sumCongr a.slots b.slots) (split a.pairs b.pairs s t
    ((positions (a.pairs+b.pairs) (s+t)).symm
      (positions (a.pairs+b.pairs) (s+t) (last a.pairs s i))))) = _
  rw [Equiv.symm_apply_apply,split_last]
  rfl

variable (P : Fin a.pairs → Spatial) (Q : Fin b.pairs → Spatial)
    (J : Fin s → Spatial) (K : Fin t → Spatial)

theorem labels_first :
    (combine a b).labels (fun i => (Fin.append P Q i,Fin.append P Q i)) (Fin.append J K) ∘
      fst a.factors b.factors = a.labels (fun i => (P i,P i)) J := by
  funext i
  obtain ⟨r,rfl⟩ := a.slots.surjective i
  rw [Function.comp_apply,← combine_first]
  rcases r with r|r|r <;> simp only [first,Sum.map_inl,Sum.map_inr,
    Term.labels_left,Term.labels_right,Term.labels_free]
  · erw [Term.labels_left]
    exact Fin.append_left _ _ _
  · erw [Term.labels_right]
    exact Fin.append_left _ _ _
  · erw [Term.labels_free]
    exact Fin.append_left _ _ _

theorem labels_last :
    (combine a b).labels (fun i => (Fin.append P Q i,Fin.append P Q i)) (Fin.append J K) ∘
      snd a.factors b.factors = b.labels (fun i => (Q i,Q i)) K := by
  funext i
  obtain ⟨r,rfl⟩ := b.slots.surjective i
  rw [Function.comp_apply,← combine_last]
  rcases r with r|r|r <;> simp only [last,Sum.map_inl,Sum.map_inr,
    Term.labels_left,Term.labels_right,Term.labels_free]
  · erw [Term.labels_left]
    exact Fin.append_right _ _ _
  · erw [Term.labels_right]
    exact Fin.append_right _ _ _
  · erw [Term.labels_free]
    exact Fin.append_right _ _ _

theorem combine_value (A : Inputs) :
    evaluate A (combine a b) (Fin.append J K) = evaluate A a J * evaluate A b K := by
  rw [evaluate,← (Fin.appendEquiv a.pairs b.pairs).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.appendEquiv_apply]
  have h (P : Fin a.pairs → Spatial) (Q : Fin b.pairs → Spatial) :
      factors A (combine a b).factors ((combine a b).labels
        (fun i => (Fin.append P Q i,Fin.append P Q i)) (Fin.append J K)) =
      factors A a.factors (a.labels (fun i => (P i,P i)) J) *
      factors A b.factors (b.labels (fun i => (Q i,Q i)) K) := by
    change factors A (a.factors ++ b.factors) _ = _
    rw [factors_append,labels_first,labels_last]
  simp only [h,← Finset.mul_sum,← Finset.sum_mul,evaluate]
  change a.coefficient * b.coefficient * _ = _
  ring

end Layout
end Curvature.Terminal.Slots
