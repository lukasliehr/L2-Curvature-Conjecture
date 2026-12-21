import Curvature.Terminal.Slots.Syntax.Trace

/-!
# Arithmetic on weighted expressions

Evaluation is computed in a spatial orthonormal basis. The operations
are on the actual lists of factors, pair slots and free slots. In
particular they introduce no auxiliary pointwise coefficients.
-/

open Module
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions

variable {s t m n w v : ℕ}

namespace Syntax

def scale (c : ℝ) (e : Expression s w) : Expression s w :=
  e.map fun a => { a with coefficient := c * a.coefficient }

def mul (e : Expression s w) (f : Expression t v) : Expression (s+t) (w+v) :=
  e.flatMap fun a => f.map (Layout.combine a)

def perm (π : Fin s ≃ Fin t) (e : Expression s w) : Expression t w :=
  e.map fun a => Layout.redirect a π

def pair (e : Expression (s+2) w) : Expression s w := e.map Layout.contract

def leaf (a : Factor) : Expression a.rank a.weight :=
  [⟨1,[a],by simp,0,finCongr (by simp [pairedRank,arity])⟩]

def unit : Expression 0 0 := [⟨1,[],rfl,0,Equiv.refl _⟩]

variable (A : Inputs)

theorem value_append (e f : Expression s w) (J : Fin s → Spatial) :
    value A (e++f) J = value A e J + value A f J := by
  simp only [value,List.map_append,List.sum_append]

theorem value_cons (a : Term s w) (e : Expression s w) (J : Fin s → Spatial) :
    value A (a::e) J = evaluate A a J + value A e J := by
  simp only [value,List.map_cons,List.sum_cons]

@[simp] theorem value_nil (J : Fin s → Spatial) : value A ([] : Expression s w) J = 0 := rfl

theorem value_scale (c : ℝ) (e : Expression s w) (J : Fin s → Spatial) :
    value A (scale c e) J = c * value A e J := by
  induction e with
  | nil => simp [scale]
  | cons a e ih =>
    unfold scale at ih
    rw [scale,List.map_cons,value_cons,value_cons,ih]
    simp only [evaluate,mul_add,mul_assoc]
    rfl

private theorem left_mul (a : Term s w) (f : Expression t v)
    (J : Fin s → Spatial) (K : Fin t → Spatial) :
    value A (f.map (Layout.combine a)) (Fin.append J K) = evaluate A a J * value A f K := by
  induction f with
  | nil => simp
  | cons b f ih =>
    rw [List.map_cons,value_cons,value_cons,Layout.combine_value,ih,mul_add]

theorem value_mul (e : Expression s w) (f : Expression t v)
    (J : Fin s → Spatial) (K : Fin t → Spatial) :
    value A (mul e f) (Fin.append J K) = value A e J * value A f K := by
  induction e with
  | nil => simp [mul]
  | cons a e ih =>
    change value A (f.map (Layout.combine a) ++ mul e f) _ = _
    rw [value_append,left_mul,ih,value_cons,add_mul]

theorem value_perm (π : Fin s ≃ Fin t) (e : Expression s w) (J : Fin t → Spatial) :
    value A (perm π e) J = value A e (J ∘ π) := by
  induction e with
  | nil => rfl
  | cons a e ih =>
    change value A (Layout.redirect a π :: perm π e) J = _
    rw [value_cons,Layout.redirect_eval,ih,value_cons]

theorem value_pair (e : Expression (s+2) w) (J : Fin s → Spatial) :
    value A (pair e) J = ∑ i, value A e (Fin.cons i (Fin.cons i J)) := by
  induction e with
  | nil => simp [pair]
  | cons a e ih =>
    change value A (Layout.contract a :: pair e) J = _
    simp only [value_cons,Layout.contract_eval,ih,Finset.sum_add_distrib]

theorem value_leaf (a : Factor) (J : Fin a.rank → Spatial) :
    value A (leaf a) J = A a J := by
  simp only [leaf,value_cons,value_nil,add_zero,evaluate,
    Fintype.sum_subsingleton _ Fin.elim0,one_mul,factors,mul_one]
  rfl

theorem value_unit (J : Fin 0 → Spatial) : value A unit J = 1 := by
  simp only [unit,value_cons,value_nil,add_zero,evaluate,
    Fintype.sum_subsingleton _ Fin.elim0,one_mul,factors]

end Syntax
end Curvature.Terminal.Slots
