import Curvature.Terminal.Slots.Derivative.Layout

/-!
# The spatial derivative as a weighted expression

For `init:slots` choose one differentiated factor per summand.
The original pairs remain paired, and the fresh spatial direction
becomes the first free argument. A chosen metric contributes zero.
-/

open Module
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions

variable {s t m n w v : ℕ}

namespace Syntax

def castWeight (h : w = v) (e : Expression s w) : Expression s v := h ▸ e

theorem castWeight_value (A : Inputs) (h : w = v) (e : Expression s w) (J : Fin s → Spatial) :
    value A (castWeight h e) J = value A e J := by subst v; rfl

abbrev weight (l : List Factor) := (l.map Factor.weight).sum

def plain (l : List Factor) : Expression (arity l) (weight l) :=
  [⟨1,l,rfl,0,Equiv.refl _⟩]

theorem plain_value (A : Inputs) (l : List Factor) (J : Fin (arity l) → Spatial) :
    value A (plain l) J = factors A l J := by
  simp only [plain,value_cons,value_nil,add_zero,evaluate,
    Fintype.sum_subsingleton _ Fin.elim0,one_mul]
  rfl

def dLeaf : (a : Factor) → Expression (a.rank+1) (a.weight+1)
  | .g => []
  | .k => leaf (.J 0)
  | .R n => leaf (.R (n+1))
  | .J n => leaf (.J (n+1))

def dProduct : (l : List Factor) → Expression (arity l+1) (weight l+1)
  | [] => []
  | a::l =>
    castWeight (show a.weight+1+weight l = weight (a::l)+1 by
      change _ = a.weight + weight l + 1; omega)
      (perm (inFirst a.rank (arity l)) (mul (dLeaf a) (plain l))) ++
    castWeight (show a.weight+(weight l+1) = weight (a::l)+1 by
      change _ = a.weight + weight l + 1; omega)
      (perm (inLast a.rank (arity l)) (mul (leaf a) (dProduct l)))

theorem dProduct_cons (A : Inputs) (a : Factor) (l : List Factor) (i : Spatial)
    (J : Fin a.rank → Spatial) (K : Fin (arity l) → Spatial) :
    value A (dProduct (a::l)) (Fin.cons i (Fin.append J K)) =
      value A (dLeaf a) (Fin.cons i J) * factors A l K +
        A a J * value A (dProduct l) (Fin.cons i K) := by
  erw [dProduct,value_append,castWeight_value,castWeight_value,value_perm,value_perm,
    inFirst_apply,inLast_apply,value_mul,value_mul,plain_value,value_leaf]
  rfl

def dTerm (a : Term s w) : Expression (s+1) (w+1) :=
  scale a.coefficient (skipPairs s a.pairs (perm (lift a.layout.symm)
    (castWeight (congrArg (· + 1) a.weight_eq) (dProduct a.factors))))

theorem dTerm_value (A : Inputs) (a : Term s w) (i : Spatial) (J : Fin s → Spatial) :
    value A (dTerm a) (Fin.cons i J) = a.coefficient *
      ∑ P : Fin a.pairs → Spatial, value A (dProduct a.factors)
        (Fin.cons i (a.labels (fun l => (P l,P l)) J)) := by
  rw [dTerm,value_scale,skipPairs_value]
  refine congrArg (a.coefficient * ·) (Finset.sum_congr rfl fun P _ => ?_)
  rw [value_perm,lift_apply,castWeight_value]
  rfl

def derivative (e : Expression s w) : Expression (s+1) (w+1) :=
  e.flatMap dTerm

theorem derivative_cons (A : Inputs) (a : Term s w) (e : Expression s w)
    (i : Spatial) (J : Fin s → Spatial) :
    value A (derivative (a::e)) (Fin.cons i J) =
      value A (dTerm a) (Fin.cons i J) + value A (derivative e) (Fin.cons i J) :=
  value_append A _ _ _

end Syntax
end Curvature.Terminal.Slots
