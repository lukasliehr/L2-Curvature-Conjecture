import Curvature.Parabolic.Interior.Mixed.Array

/-!
# Spatial products with the two extreme terms removed

Lemma 72.20, `st:fd096-2:spatial-remainders`. For an ordered
differentiation word count the split products recursively. The
commutator estimates use only bounds for the surviving allocations.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial.SpatialRemainders
open Parabolic.Interior (Event)
open Parabolic.Interior.Mixed (jet spatial)
open Parabolic.Interior

abbrev Word := List (Fin 2)
abbrev Scalar := Event → ℝ
abbrev J (l : Word) (f : Scalar) := jet (spatial l) f

theorem append (l k : Word) (f : Scalar) : J (l++k) f = J l (J k f) := by
  rw [J,spatial,List.map_append,Mixed.jet_append]
  rfl

variable {Ω : Set Event} {x : Event} {f g : Scalar} {M : ℝ}
    (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) (hx : x ∈ Ω)
include ho hf hg hx

theorem product_step (l : Word) (i : Fin 2) :
    J (l++[i]) (fun y => f y * g y) x =
      J l (fun y => f y * J [i] g y) x + J l (fun y => J [i] f y * g y) x := by
  rw [J,spatial,List.map_append]
  exact Mixed.last_product ho hf hg hx (some i) (spatial l)

theorem product (l : Word) (h : ∀ a b : Word, a.length + b.length = l.length →
    |J a f x| * |J b g x| ≤ M) :
    |J l (fun y => f y * g y) x| ≤ 2^l.length * M := by
  induction l using List.reverseRecOn generalizing f g with
  | nil => simpa [J,spatial,abs_mul] using h [] [] rfl
  | append_singleton l i ih =>
    rw [product_step ho hf hg hx,List.length_append,List.length_singleton,pow_succ]
    have h₁ := ih hf (Mixed.smooth ho hg (spatial [i])) (fun a b he => by
      rw [← append]; exact h _ _ (by simp [← he,Nat.add_assoc]))
    have h₂ := ih (Mixed.smooth ho hf (spatial [i])) hg (fun a b he => by
      rw [← append]; exact h _ _ (by simp; omega))
    exact (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem left (hM : 0 ≤ M) (l : Word) (h : ∀ a b : Word, a.length + b.length = l.length →
    0 < a.length → |J a f x| * |J b g x| ≤ M) :
    |J l (fun y => f y * g y) x - f x * J l g x| ≤ 2^l.length * M := by
  induction l using List.reverseRecOn generalizing f g with
  | nil => simpa [J,spatial] using hM
  | append_singleton l i ih =>
    rw [product_step ho hf hg hx,append l [i] g,add_sub_right_comm,
      List.length_append,List.length_singleton,pow_succ]
    have h₁ := ih hf (Mixed.smooth ho hg (spatial [i])) (fun a b he ha => by
      rw [← append]; exact h _ _ (by simp [← he,Nat.add_assoc]) ha)
    have h₂ := product ho (Mixed.smooth ho hf (spatial [i])) hg hx l (M := M) (fun a b he => by
      rw [← append]; exact h _ _ (by simp; omega) (by simp))
    exact (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem both (hM : 0 ≤ M) (l : Word) (hl : 0 < l.length)
    (h : ∀ a b : Word, a.length + b.length = l.length →
      0 < a.length → 0 < b.length → |J a f x| * |J b g x| ≤ M) :
    |J l (fun y => f y * g y) x - f x * J l g x - J l f x * g x| ≤ 2^l.length * M := by
  induction l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton l i _ =>
    rw [product_step ho hf hg hx,append l [i] g,append l [i] f,List.length_append,
      List.length_singleton,pow_succ]
    have h₁ := left ho hf (Mixed.smooth ho hg (spatial [i])) hx hM l (fun a b he ha => by
      rw [← append]; exact h _ _ (by simp [← he,Nat.add_assoc]) ha (by simp))
    have h₂ := left ho hg (Mixed.smooth ho hf (spatial [i])) hx hM l (fun a b he ha => by
      rw [← append,mul_comm]; exact h _ _ (by simp; omega) (by simp) ha)
    have hs := (abs_add_le ..).trans (add_le_add h₁ h₂)
    rw [show (fun y => g y * J [i] f y) = (fun y => J [i] f y * g y) from
      funext fun _ => mul_comm _ _,mul_comm (g x)] at hs
    refine le_trans (le_of_eq ?_) (hs.trans_eq (by ring : _ = _))
    congr 1
    ring

end Curvature.Initial.SpatialRemainders
