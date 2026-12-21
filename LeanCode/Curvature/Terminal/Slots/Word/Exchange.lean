import Curvature.Terminal.Slots.Word.Linked

/-!
# Interchanging two neighbouring derivative positions

For `init:slots` first distribute the prefix between the two
curvature factors. For each acted-on position, the number of lower
derivatives is the total order minus two. The symbol split includes
the case where the acted-on position is itself a derivative.
-/

open Module Set
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions
open Registration.Prefix.Commute (Word Jet block inverse entries opposite pick pre action distribute)
open DivCurl.MaximalVacuum (slotEmbedding)
open Registration.Prefix

def bag (A : Pattern) : Multiset ℕ := names A
def atomName (a : Letter) : Multiset ℕ := names [a]

theorem bag_append (A B : Pattern) : bag (A++B) = bag A + bag B := by
  rw [bag,names_append]
  rfl

theorem bag_cons (a : Letter) (A : Pattern) : bag (a::A) = atomName a + bag A := by
  cases a <;> rfl

theorem bag_perm {A B : Pattern} : (names A).Perm (names B) ↔ bag A = bag B :=
  Multiset.coe_eq_coe.symm

def contribution (X : Jet) (U V : Word) (a b : Slot) (W : Word) (j : ℕ) :=
  ∑ l, ∑ r, WeylArray.lorentz l r * X (U ++ [a,b,W.getD j 0,r]) * X (V ++ W.set j l)

theorem contribution_middle (X : Jet) (U V L R : Word) (a b x : Slot) :
    contribution X U V a b (L ++ x::R) L.length =
      linked X (U ++ [a,b,x]) (V ++ L) R := by
  simp only [contribution,linked,get_middle,set_middle,List.append_assoc,List.cons_append,
    List.nil_append]

def Lower (q : ℕ) := ∀ n ≤ q, Order n

variable {q : ℕ} (h : Lower q)

include h

theorem one_contribution (P Q : Pattern) (a b : Letter) (W : Pattern)
    (hW : 4 ≤ W.length) (ht : P.length + Q.length + 2 + W.length = 4+(q+1))
    (j : Fin W.length) :
    Has inputs (q+3) (names ((P++Q) ++ a::b::W)) (fun d ρ =>
      contribution d.val.jet (plug ρ P) (plug ρ Q) (mark ρ a) (mark ρ b) (plug ρ W) j.val) := by
  let n := Q.length + W.length - 4
  have hn : n ≤ q := by unfold n; omega
  have hq : P.length+2+(n+2) = q+3 := by unfold n; omega
  obtain ⟨L,x,R,he,hj⟩ := split_at W j
  have hh : ∀ t, Captures n ((Q++L) ++ t::R) := by
    intro t
    apply h n hn
    unfold n
    have hl := congrArg List.length he
    simp only [List.length_append,List.length_cons] at hl ⊢
    omega
  have hp : ∀ t, Captures P.length ((P++[a,b,x]) ++ [t]) := by
    intro t
    apply h _ (by omega)
    simp
    omega
  have H := (has_linked _ _ _ hp hh).weight hq
  have hπ : (names (P++[a,b,x]) ++ (names (Q++L) ++ names R)).Perm
      (names ((P++Q) ++ a::b::W)) := by
    rw [← names_append,← names_append,bag_perm,he]
    simp only [bag_append,bag_cons,show bag [] = 0 from rfl,add_zero]
    ac_rfl
  refine (H.perm hπ).congr ?_
  intro d ρ
  rw [hj,he,plug_append ρ L,plug_cons,← plug_length ρ L,contribution_middle]
  simp only [plug_append,plug_cons,plug_nil]

theorem split_action (P Q : Pattern) (a b : Letter) (W : Pattern)
    (hW : 4 ≤ W.length) (ht : P.length + Q.length + 2 + W.length = 4+(q+1)) :
    Has inputs (q+3) (names ((P++Q) ++ a::b::W)) (fun d ρ =>
      action WeylArray.lorentz (pre (plug ρ P) d.val.jet)
        (pre (plug ρ Q) d.val.jet) (mark ρ a) (mark ρ b) (plug ρ W)) := by
  refine (Has.sum (F := fun j d ρ =>
    contribution d.val.jet (plug ρ P) (plug ρ Q) (mark ρ a) (mark ρ b) (plug ρ W)
      (j : Fin W.length).val) (one_contribution h P Q a b W hW ht)).congr ?_
  intro d ρ
  unfold action
  refine Fintype.sum_equiv (finCongr (plug_length ρ W).symm) _ _ fun i => ?_
  simp only [contribution,pre,← List.getD_eq_get (l := plug ρ W) 0,finCongr_apply,Fin.val_cast]

theorem exchange (A : Pattern) (a b : Letter) (W : Pattern)
    (hW : 4 ≤ W.length) (ht : A.length + 2 + W.length = 4+(q+1))
    (hu : Captures (q+1) (A ++ b::a::W)) : Captures (q+1) (A ++ a::b::W) := by
  have herr : Has inputs (q+3) (names (A ++ a::b::W)) (fun d ρ =>
      distribute (plug ρ A) fun P Q => action WeylArray.lorentz (pre P d.val.jet)
        (pre Q d.val.jet) (mark ρ a) (mark ρ b) (plug ρ W)) := by
    refine has_distribute A (fun d ρ P Q => action WeylArray.lorentz (pre P d.val.jet)
      (pre Q d.val.jet) (mark ρ a) (mark ρ b) (plug ρ W)) ?_
    intro P Q hp
    have hl := hp.length_eq
    rw [List.length_append] at hl
    exact (split_action h P Q a b W hW (by omega)).perm (names_perm (hp.append_right _))
  unfold Captures at hu ⊢
  have hπ := names_perm ((List.Perm.swap a b W).append_left A)
  refine ((hu.perm hπ).add herr).congr ?_
  intro d ρ
  have hh := d.val.adjacent (plug ρ A) (mark ρ a) (mark ρ b) (plug ρ W) (by simpa)
  simp only [observed,plug_append,plug_cons]
  exact ((sub_eq_iff_eq_add'.mp hh).symm)

theorem spatial_anywhere (A W : Pattern) (a : ℕ) (hW : 4 ≤ W.length)
    (ht : A.length + 1 + W.length = 4+(q+1)) :
    Captures (q+1) (A ++ some a::W) := by
  induction A using List.reverseRecOn generalizing W with
  | nil =>
    simp only [List.length_nil] at ht
    exact spatial_slot (h q le_rfl) W (by omega) a
  | append_singleton A b ih =>
    simp only [List.length_append,List.length_singleton] at ht
    rw [List.append_assoc,List.singleton_append]
    refine exchange h A b (some a) W hW (by omega) ?_
    apply ih
    · simp; omega
    · simp; omega

end Curvature.Terminal.Slots
