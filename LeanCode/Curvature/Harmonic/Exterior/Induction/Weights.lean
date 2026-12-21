import Curvature.Harmonic.Exterior.Induction.Basic

/-!
# Distribution of the derivative orders in the error terms

Count a factor of order b with weight b+1. At order two the only
possibilities are a differentiated pair and an undifferentiated
triple. At higher orders, two factors too large for the supremum
bound must exhaust the entire weight and both admit an L⁴ bound.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Induction

open Calculus.ProductDerivative (Component Factor Field Word ordered)

variable {l k : List Factor} {n : ℕ}

theorem weight_pos (a : Factor) : 1 ≤ a.degree := Nat.succ_pos _

theorem length_le (l : List Factor) : l.length ≤ (l.map Factor.degree).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := weight_pos a
    omega

theorem product_perm (G J : Field) (h : l.Perm k) : product G J l = product G J k := by
  funext x
  exact (h.map (fun a => a.value G J x)).prod_eq

theorem order_two (hd : (l.map Factor.degree).sum = 3) (hl : 2 ≤ l.length) :
    (∃ a b : Factor, l.Perm [a,b] ∧ a.degree = 2 ∧ b.degree = 1) ∨
    (∃ a b c : Factor, l = [a,b,c] ∧ a.degree = 1 ∧ b.degree = 1 ∧ c.degree = 1) := by
  match l with
  | [] => simp at hl
  | [_] => simp at hl
  | [a,b] =>
    have := weight_pos a
    have := weight_pos b
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hd
    by_cases h : a.degree = 2
    · exact .inl ⟨a,b,.refl _,h,by omega⟩
    · exact .inl ⟨b,a,List.Perm.swap _ _ _,by omega,by omega⟩
  | [a,b,c] =>
    have := weight_pos a
    have := weight_pos b
    have := weight_pos c
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hd
    exact .inr ⟨a,b,c,rfl,by omega,by omega,by omega⟩
  | a::b::c::d::t =>
    have := length_le (a::b::c::d::t)
    rw [hd] at this
    simp only [List.length_cons] at this
    omega

theorem order_higher (hn : 3 ≤ n) (hd : (l.map Factor.degree).sum = n+1)
    (hl : 2 ≤ l.length) :
    (∃ (a : Factor) (k : List Factor), l.Perm (a::k) ∧ a.degree ≤ n ∧
      ∀ b ∈ k, b.degree + 2 ≤ n) ∨
    (∃ a b : Factor, l.Perm [a,b] ∧ a.degree + 1 ≤ n ∧ b.degree + 1 ≤ n) := by
  classical
  by_cases hs : ∀ a ∈ l, a.degree + 2 ≤ n
  · cases l with
    | nil => simp at hl
    | cons a k =>
      have := hs a (List.mem_cons_self ..)
      exact .inl ⟨a,k,.refl _,by omega,fun _ hb => hs _ (List.mem_cons_of_mem _ hb)⟩
  push Not at hs
  obtain ⟨a,ha,ha'⟩ := hs
  let k := l.erase a
  have he : l.Perm (a::k) := List.perm_cons_erase ha
  have he₁ := (he.map Factor.degree).sum_eq
  rw [hd,List.map_cons,List.sum_cons] at he₁
  by_cases hk : ∀ b ∈ k, b.degree + 2 ≤ n
  · have := he.length_eq
    rw [List.length_cons] at this
    have := length_le k
    exact .inl ⟨a,k,he,by omega,hk⟩
  push Not at hk
  obtain ⟨b,hb,hb'⟩ := hk
  let t := k.erase b
  have hf : k.Perm (b::t) := List.perm_cons_erase hb
  have he₂ := (hf.map Factor.degree).sum_eq
  rw [List.map_cons,List.sum_cons] at he₂
  have ht := length_le t
  have ht' : t = [] := List.length_eq_zero_iff.mp (by omega)
  rw [ht'] at hf
  exact .inr ⟨a,b,he.trans (hf.cons a),by omega,by omega⟩

end Curvature.Harmonic.ExteriorChart.Induction
