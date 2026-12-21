import Curvature.Terminal.Slots.Word.State

/-!
# Old-slot corrections for a new spatial direction

In `init:slots` changing an old spatial argument to the normal
releases two labels for the second form. Changing a normal to a
spatial argument contracts that new position against the second
slot of the second form. This rule treats old derivative arguments
and curvature arguments identically.
-/

open Module Set
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions
open Registration.Prefix.Commute (Word Jet block inverse entries opposite pick pre action distribute)
open DivCurl.MaximalVacuum (slotEmbedding)
open Registration.Prefix

theorem move_name {α : Type*} (a : α) (u v : List α) : (u ++ a::v).Perm (a::(u++v)) := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    (List.perm_append_comm (l₁ := u) (l₂ := [a])).append_right v

theorem split_at {α : Type*} (w : List α) (j : Fin w.length) :
    ∃ (l : List α) (x : α) (r : List α), w = l ++ x::r ∧ j.val = l.length := by
  induction w with
  | nil => exact Fin.elim0 j
  | cons a t ih =>
    cases j using Fin.cases with
    | zero => exact ⟨[],a,t,rfl,rfl⟩
    | succ i =>
      obtain ⟨l,x,r,he,hj⟩ := ih i
      exact ⟨a::l,x,r,by rw [he]; rfl,congrArg Nat.succ hj⟩

theorem set_middle (l : Word) (x y : Slot) (r : Word) :
    (l ++ x::r).set l.length y = l ++ y::r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem get_middle (l : Word) (x : Slot) (r : Word) :
    (l ++ x::r).getD l.length 0 = x := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem letter_product (a b : ℕ) :
    Has inputs 1 [a,b] (fun p ρ => Inputs.second p.val.input (ρ a) (ρ b)) := by
  refine realize ![a,b] (by simp [List.ofFn_succ]) (Syntax.leaf .k) ?_
  intro p ρ
  erw [Syntax.value_leaf]
  exact Inputs.second_eq (inputs p) (ρ ∘ ![a,b])

variable {q : ℕ} (h : Order q)

include h

theorem old_slot (W : Pattern) (hW : W.length = 4+q) (a : ℕ) (j : Fin W.length) :
    Has inputs (q+3) (a::names W) (fun p ρ => p.val.correction (ρ a) (plug ρ W) j.val) := by
  obtain ⟨l,x,r,he,hj⟩ := split_at W j
  generalize j.val = n at hj ⊢
  subst n
  subst W
  cases x with
  | some b =>
    have hh : Has inputs (q+2) (names (l ++ none::r)) (observed (l ++ none::r)) :=
      h _ (by simpa using hW)
    have hπ : ([a,b] ++ names (l ++ none::r)).Perm (a::names (l ++ some b::r)) := by
      simp only [names_append,names_cons,names_zero,List.cons_append,List.nil_append]
      exact ((move_name b _ _).symm).cons a
    refine (((letter_product a b).mul hh).perm hπ).weight (by omega) |>.congr ?_
    intro p ρ
    simp only [observed,State.correction,plug_append,plug_cons,mark,
      ← plug_length ρ l,get_middle,set_middle,Fin.cases_succ]
  | none =>
    obtain ⟨b,hb⟩ := fresh (a::names (l ++ none::r))
    have hh : Has inputs (q+2) (names (l ++ some b::r)) (observed (l ++ some b::r)) :=
      h _ (by simpa using hW)
    have hπ : ([a,b] ++ names (l ++ some b::r)).Perm (b::b::a::names (l ++ none::r)) := by
      simp only [names_append,names_cons,names_zero,List.cons_append,List.nil_append]
      refine (((move_name b _ _).cons b).cons a).trans ?_
      exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons b)
    have hi := (((letter_product a b).mul hh).perm hπ).trace hb
    refine (hi.weight (show 1+(q+2) = q+3 by omega)).congr ?_
    intro p ρ
    simp only [names_append,names_zero,List.mem_cons,List.mem_append,not_or] at hb
    rw [State.correction,plug_append,plug_cons,mark,← plug_length ρ l,get_middle,Fin.cases_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [observed,plug_append,plug_cons,mark,Function.update_self,
      Function.update_of_ne (Ne.symm hb.1),plug_update ρ i hb.2.1,plug_update ρ i hb.2.2,set_middle]

theorem spatial_slot (W : Pattern) (hW : W.length = 4+q) (a : ℕ) :
    Captures (q+1) (some a::W) := by
  have hc : Has inputs (q+3) (a::names W)
      (fun p ρ => p.val.extra (ρ a) (plug ρ W)) := by
    refine (Has.sum (F := fun j p ρ => p.val.correction (ρ a) (plug ρ W) (j : Fin W.length).val)
      (old_slot h W hW a)).congr ?_
    intro p ρ
    exact Fintype.sum_equiv (finCongr (plug_length ρ W).symm) _ _ (fun _ => rfl)
  exact ((head_rule h W hW a).add hc).congr fun _ _ => sub_add_cancel _ _

end Curvature.Terminal.Slots
