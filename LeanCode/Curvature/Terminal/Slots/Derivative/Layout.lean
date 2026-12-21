import Curvature.Terminal.Slots.Syntax

/-!
# Routing a new derivative slot

For `init:slots` the newly inserted slot is first. When a product
is differentiated the chosen factor receives this slot, while the
other retains its old positions. A traced pair skips over the new
position.
-/

open Module
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions

variable {s t m n w v : ℕ}

namespace Syntax

def lift (e : Fin s ≃ Fin t) : Fin (s+1) ≃ Fin (t+1) :=
  (finSuccEquiv s).trans ((Equiv.optionCongr e).trans (finSuccEquiv t).symm)

theorem lift_apply (π : Fin s ≃ Fin t) (i : Spatial) (J : Fin t → Spatial) :
    Fin.cons i J ∘ lift π = Fin.cons i (J ∘ π) := by
  funext k
  cases k using Fin.cases <;> simp [lift]

def inFirst (s t : ℕ) : Fin (s+1+t) ≃ Fin (s+t+1) where
  toFun := Fin.append (Fin.cons 0 (fun i => (Fin.castAdd t i).succ))
    (fun j => (Fin.natAdd s j).succ)
  invFun := Fin.cons (Fin.castAdd t 0) (Fin.append (fun i => Fin.castAdd t i.succ)
    (Fin.natAdd (s+1)))
  left_inv k := by
    induction k using Fin.addCases with
    | left i => cases i using Fin.cases <;> simp
    | right i => simp
  right_inv k := by
    cases k using Fin.cases with
    | zero => simp
    | succ k => induction k using Fin.addCases <;> simp

def inLast (s t : ℕ) : Fin (s+(t+1)) ≃ Fin (s+t+1) where
  toFun := Fin.append (fun i => (Fin.castAdd t i).succ)
    (Fin.cons 0 (fun j => (Fin.natAdd s j).succ))
  invFun := Fin.cons (Fin.natAdd s 0) (Fin.append (Fin.castAdd (t+1))
    (fun j => Fin.natAdd s j.succ))
  left_inv k := by
    induction k using Fin.addCases with
    | left i => simp
    | right i => cases i using Fin.cases <;> simp
  right_inv k := by
    cases k using Fin.cases with
    | zero => simp
    | succ k => induction k using Fin.addCases <;> simp

theorem inFirst_apply (i : Spatial) (J : Fin s → Spatial) (K : Fin t → Spatial) :
    Fin.cons i (Fin.append J K) ∘ inFirst s t = Fin.append (Fin.cons i J) K := by
  funext k
  induction k using Fin.addCases with
  | left j => cases j using Fin.cases <;> simp [inFirst]
  | right j => simp [inFirst]

theorem inLast_apply (i : Spatial) (J : Fin s → Spatial) (K : Fin t → Spatial) :
    Fin.cons i (Fin.append J K) ∘ inLast s t = Fin.append J (Fin.cons i K) := by
  funext k
  induction k using Fin.addCases with
  | left j => simp [inLast]
  | right j => cases j using Fin.cases <;> simp [inLast]

def pastPair (s : ℕ) : Equiv.Perm (Fin (s+3)) where
  toFun := Fin.cons 1 (Fin.cons 2 (Fin.cons 0 (fun i => i.succ.succ.succ)))
  invFun := Fin.cons 2 (Fin.cons 0 (Fin.cons 1 (fun i => i.succ.succ.succ)))
  left_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    cases k using Fin.cases <;> rfl
  right_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    cases k using Fin.cases <;> rfl

theorem pastPair_apply (i j : Spatial) (J : Fin s → Spatial) :
    Fin.cons j (Fin.cons j (Fin.cons i J)) ∘ (pastPair s).symm =
      Fin.cons i (Fin.cons j (Fin.cons j J)) := by
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · rfl
  refine Fin.cases ?_ (fun x => ?_) l
  · rfl
  cases x using Fin.cases <;> rfl

def skipPairs (s : ℕ) : (m : ℕ) → Expression (pairedRank m s + 1) w → Expression (s+1) w
  | 0, e => e
  | m+1, e => skipPairs s m (pair (perm (pastPair (pairedRank m s)).symm e))

theorem skipPairs_value (A : Inputs) (e : Expression (pairedRank m s + 1) w)
    (i : Spatial) (J : Fin s → Spatial) :
    value A (skipPairs s m e) (Fin.cons i J) =
      ∑ P : Fin m → Spatial, value A e (Fin.cons i (fill J m (fun a => (P a,P a)))) := by
  induction m with
  | zero =>
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    rfl
  | succ m ih =>
    rw [skipPairs,ih,DivCurl.sum_tuples_succ,Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [value_pair]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [value_perm,pastPair_apply,fill]
    rfl

end Syntax
end Curvature.Terminal.Slots
