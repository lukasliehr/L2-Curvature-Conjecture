import Curvature.Hilbert.CovariantProducts.Lift
import Curvature.DivCurl.Recovery.Current.Slots

/-!
# Disjoint cross contractions

For `st:fm006-2:covariant-products`, the two equivalences classify
all original slots as paired or free. The first summands identify
the paired slots with the same set of labels. The last equivalence
encodes an arbitrary ordering of all the remaining slots.
-/

open Module
noncomputable section

namespace Curvature.Hilbert.CovariantProducts
open Tensor Tensor.WeightedContractions
open Commuted (Op)

variable {r s t a b d : ℕ}

structure Cross (r s t d a b : ℕ) where
  first : Fin r ≃ Fin d ⊕ Fin a
  second : Fin s ≃ Fin d ⊕ Fin b
  order : Fin a ⊕ Fin b ≃ Fin t

def collect (t : ℕ) : (d : ℕ) → Op r s (pairedRank d t) → Op r s t
  | 0, A => A
  | d+1, A => collect t d (.trace A)

namespace Cross
variable (c : Cross r s t d a b)

def placement : Fin (r+s) ≃ Fin (pairedRank d t) :=
  finSumFinEquiv.symm.trans ((c.first.sumCongr c.second).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) c.order)).trans
        (positions d t)))))

def op : Op r s t := collect t d (.perm .tensor c.placement)

variable {ι : Type*}

def join (e : Fin r ≃ Fin d ⊕ Fin a) (I : Fin d → ι) (J : Fin a → ι) : Fin r → ι :=
  Sum.elim I J ∘ e

def merge (e : Fin r ≃ Fin d ⊕ Fin a) (ι : Type*) :
    (Fin d → ι) × (Fin a → ι) ≃ (Fin r → ι) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr e.symm (Equiv.refl _))

theorem merge_apply (e : Fin r ≃ Fin d ⊕ Fin a) (I : Fin d → ι) (J : Fin a → ι) :
    merge e ι (I,J) = join e I J := by
  funext k
  change (Equiv.sumArrowEquivProdArrow _ _ _).symm (I,J) (e k) = Sum.elim I J (e k)
  cases e k <;> rfl

theorem labels (I : Fin d → ι) (J : Fin t → ι) :
    fill J d (fun i => (I i,I i)) ∘ c.placement =
      Fin.append (join c.first I (fun i => J (c.order (.inl i))))
        (join c.second I (fun i => J (c.order (.inr i)))) := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro j
    rw [Function.comp_apply,placement,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
      Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Fin.append_left,join,Function.comp_apply]
    cases c.first j with
    | inl l => exact fill_left J (fun i => (I i,I i)) l
    | inr l => exact fill_free J (fun i => (I i,I i)) (c.order (.inl l))
  · intro j
    rw [Function.comp_apply,placement,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
      Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,Fin.append_right,join,Function.comp_apply]
    cases c.second j with
    | inl l => exact fill_right J (fun i => (I i,I i)) l
    | inr l => exact fill_free J (fun i => (I i,I i)) (c.order (.inr l))

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V)

theorem collect_eval (P : Tensor V 0 r) (Q : Tensor V 0 s) (d : ℕ)
    (A : Op r s (pairedRank d t)) :
    (collect t d A).eval L P Q = traces L t d (A.eval L P Q) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [collect,ih]
    rfl

variable (hs : ∀ u v, L u v = L v u) (e : Basis (Fin 3) ℝ V)
    (he : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)

include hs he in
theorem components_formula (P : Tensor V 0 r) (Q : Tensor V 0 s) (J : Fin t → Fin 3) :
    components e 0 t (c.op.eval L P Q) (Fin.elim0,J) =
      ∑ I : Fin d → Fin 3, components e 0 r P
        (Fin.elim0,join c.first I (fun i => J (c.order (.inl i)))) *
        components e 0 s Q (Fin.elim0,join c.second I (fun i => J (c.order (.inr i)))) := by
  rw [op,collect_eval,DivCurl.Recovery.Current.traces_ortho L hs e he]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Op.eval,Op.eval,permute_components,Equiv.symm_symm,c.labels]
  exact Op.tensor_components _ _ _ _ _

end Cross
end Curvature.Hilbert.CovariantProducts
