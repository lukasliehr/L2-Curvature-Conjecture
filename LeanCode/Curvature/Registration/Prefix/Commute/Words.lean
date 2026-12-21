import Curvature.Algebra.Components
import Mathlib.Data.List.GetD

/-!
# Ordered derivative words and all their splittings

In `jet:commute` a subset of positions is a Boolean mask. Both subwords
retain the original order, including repeated letters. The full word
passed to a jet ends with its four curvature slots.
-/

open Matrix
noncomputable section

namespace Curvature.Registration.Prefix.Commute

abbrev Word := List Slot
abbrev Jet := Word → ℝ
abbrev Metric := Matrix Slot Slot ℝ

def pick : (A : Word) → (Fin A.length → Bool) → Word
  | [],_ => []
  | a::A,S => if S 0 then a :: pick A (fun i => S i.succ)
    else pick A (fun i => S i.succ)

def opposite {n : ℕ} (S : Fin n → Bool) (i : Fin n) : Bool := !(S i)

theorem pick_length (A : Word) (S : Fin A.length → Bool) :
    (pick A S).length + (pick A (opposite S)).length = A.length := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have H := ih (fun i => S i.succ)
    unfold opposite at H
    cases h : S 0 <;> simp only [pick,opposite,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true,List.length_cons] at *
    all_goals omega

def distribute (A : Word) (F : Word → Word → ℝ) :=
  ∑ S : Fin A.length → Bool, F (pick A S) (pick A (opposite S))

@[simp] theorem distribute_nil (F : Word → Word → ℝ) : distribute [] F = F [] [] := by
  change (∑ _ : Fin 0 → Bool, F [] []) = _
  simp

theorem distribute_cons (a : Slot) (A : Word) (F : Word → Word → ℝ) :
    distribute (a::A) F = distribute A (fun l r => F (a::l) r + F l (a::r)) := by
  unfold distribute
  erw [← (Fin.consEquiv (fun _ : Fin (A.length+1) => Bool)).sum_comp,Fintype.sum_prod_type,
    Fintype.sum_bool,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [pick,opposite]
  rfl

theorem distribute_swap (A : Word) (F : Word → Word → ℝ) :
    distribute A (fun l r => F r l) = distribute A F := by
  have hi : Function.Involutive (opposite (n := A.length)) := fun S =>
    funext fun i => Bool.not_not (S i)
  let e : (Fin A.length → Bool) ≃ (Fin A.length → Bool) := ⟨opposite,opposite,hi,hi⟩
  refine Fintype.sum_equiv e _ _ fun S => ?_
  change F (pick A (opposite S)) (pick A S) =
    F (pick A (opposite S)) (pick A (opposite (opposite S)))
  rw [hi S]

def pre (A : Word) (X : Jet) : Jet := fun l => X (A ++ l)

def block (X : Jet) (A : Word) : Components := fun a b c d => X (A ++ [a,b,c,d])

def trace (G : Metric) (X : Jet) (E : Word) : ℝ :=
  ∑ μ, ∑ ν, G μ ν * X (μ::ν::E)

def action (G : Metric) (X Y : Jet) (a b : Slot) (E : Word) :=
  ∑ t : Fin E.length, ∑ l, ∑ r, G l r * X [a,b,E.get t,r] * Y (E.set t.val l)

def crossed (G : Metric) (X Y : Jet) (b : Slot) (E : Word) :=
  2 * ∑ μ, ∑ ν, G μ ν *
    ∑ t : Fin E.length, ∑ l, ∑ r, G l r * X [μ,b,E.get t,r] * Y (ν :: E.set t.val l)

def productList (G : Metric) (X : Jet) (I : Word) (a b c d : Slot) :=
  distribute I fun P Q => WeylArray.metricSymP G (block X P) (block X Q) a b c d

/-- Prefix `A` is exactly the tuple strictly before the chosen
derivative. Each step fixes its next position before recursing. -/
def actionList (G : Metric) (X : Jet) (J : Word) : Word → Word → ℝ
  | _,[] => 0
  | A,b::I => (distribute A fun P Q => crossed G (pre P X) (pre Q X) b (I ++ J)) +
      actionList G X J (A ++ [b]) I

theorem product_order {A : Word} (h : 0 < A.length) (S : Fin A.length → Bool)
    (G : Metric) (X : Jet) :
    ∃ P Q, 0 < P.length ∧ P.length + Q.length = A.length ∧
      WeylArray.metricSymP G (block X (pick A S)) (block X (pick A (opposite S))) =
        WeylArray.metricSymP G (block X P) (block X Q) := by
  have hh := pick_length A S
  by_cases hp : 0 < (pick A S).length
  · exact ⟨_,_,hp,hh,rfl⟩
  refine ⟨pick A (opposite S),pick A S,by omega,by omega,?_⟩
  funext a b c d
  simp only [WeylArray.metricSymP,add_comm]

/-- The paired derivative has zero-based position `A.length - P.length`.
Its factor has positive order. The replacement index may itself be
one of the remaining derivative positions. -/
theorem crossed_order (A I : Word) (S : Fin A.length → Bool) :
    let P := pick A S
    let Q := pick A (opposite S)
    Q.length = A.length - P.length ∧
      0 < Q.length + 1 + I.length ∧
      P.length + (Q.length + 1 + I.length) = A.length + 1 + I.length := by
  have hh := pick_length A S
  dsimp only
  omega

end Curvature.Registration.Prefix.Commute
