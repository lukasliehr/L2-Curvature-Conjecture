import Curvature.Terminal.Slots.Word.Spatial

/-!
# Joining a spatial pair in an ambient contraction

For `init:slots` the ambient inverse metric is diagonal in the adapted
frame. The time summand inserts two normals with coefficient −1.
A fresh spatial label joins the two remaining slots and is then
summed away. The older arguments can have repeated labels.
-/

open Module Set
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions
open Registration.Prefix.Commute (Word Jet block inverse entries opposite pick pre action distribute)
open DivCurl.MaximalVacuum (slotEmbedding)
open Registration.Prefix

def linked (X : Jet) (U V W : Word) :=
  ∑ l, ∑ r, WeylArray.lorentz l r * X (U ++ [r]) * X (V ++ l :: W)

theorem linked_eq (X : Jet) (U V W : Word) :
    linked X U V W = - (X (U ++ [0]) * X (V ++ 0 :: W)) +
      ∑ i : Spatial, X (U ++ [i.succ]) * X (V ++ i.succ :: W) := by
  simp only [linked,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  rw [Fin.sum_univ_succ]
  simp

theorem has_linked (U V W : Pattern) {p q : ℕ}
    (hu : ∀ x, Captures p (U ++ [x])) (hv : ∀ x, Captures q (V ++ x :: W)) :
    Has inputs (p+2+(q+2)) (names U ++ (names V ++ names W)) (fun d ρ =>
      linked d.val.jet (plug ρ U) (plug ρ V) (plug ρ W)) := by
  unfold Captures at hu hv
  obtain ⟨a,ha⟩ := fresh (names U ++ (names V ++ names W))
  have hs : (names (U ++ [some a]) ++ names (V ++ some a :: W)).Perm
      (a :: a :: (names U ++ (names V ++ names W))) := by
    simp only [names_append,names_cons,names_nil,List.append_assoc,List.singleton_append]
    refine (move_name a _ _).trans ?_
    apply List.Perm.cons
    rw [← List.append_assoc]
    exact (move_name a _ _).trans (by rw [List.append_assoc])
  have ht := (((hu (some a)).mul (hv (some a))).perm hs).trace ha
  have hn := (hu none).mul (hv none)
  simp only [names_append,names_zero,names_nil,List.append_nil] at hn
  refine (hn.neg.add ht).congr ?_
  intro d ρ
  rw [linked_eq]
  simp only [List.mem_append,not_or] at ha
  simp only [observed,plug_append,plug_cons,plug_nil,mark,Function.update_self,
    plug_update ρ _ ha.1,plug_update ρ _ ha.2.1,plug_update ρ _ ha.2.2]

theorem has_distribute {w : ℕ} {l : Names} (A : Pattern)
    (F : Sample → Values → Word → Word → ℝ)
    (h : ∀ P Q : Pattern, (P ++ Q).Perm A →
      Has inputs w l (fun d ρ => F d ρ (plug ρ P) (plug ρ Q))) :
    Has inputs w l (fun d ρ => distribute (plug ρ A) (F d ρ)) := by
  induction A generalizing F with
  | nil => simpa only [plug_nil,Commute.distribute_nil] using h [] [] (List.Perm.refl _)
  | cons a A ih =>
    let G := fun d ρ P Q => F d ρ (mark ρ a::P) Q + F d ρ P (mark ρ a::Q)
    have he (P Q : Pattern) (hp : (P++Q).Perm A) :
        Has inputs w l (fun d ρ => G d ρ (plug ρ P) (plug ρ Q)) :=
      (h (a::P) Q (hp.cons a)).add
        (h P (a::Q) ((move_name a _ _).trans (hp.cons a)))
    exact (ih G he).congr fun d ρ => (Commute.distribute_cons _ _ _).symm

end Curvature.Terminal.Slots
