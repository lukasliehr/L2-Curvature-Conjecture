import Curvature.Registration.Prefix.Slots.Curvature
import Curvature.ScalarRegion.ConnectionProducts.Frame

/-!
# Products in adjacent-slot errors

For `jet:slot`, every adjacent interchange contributes a finite linear
combination of products of two lower jets. The factor orders add up
to the original derivative order minus two.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


open Commute (pick opposite)

theorem derivative (i : Slot) (l : List Slot) (hl : 4 ≤ l.length) :
    w.{u} (i::l) = d i (w l) -
      ∑ t : Fin l.length, ∑ a, coeff i a (l.get t) * w (l.set t.val a) := by
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨J,rfl⟩ := Commute.word_eq hq
  funext R p
  have he := ScalarRegion.ConnectionProducts.jet_derivative R.C Bel.basis q J i p
  erw [← Commute.cons_word,w_ofFn R (q := q+1),Pi.sub_apply,Pi.sub_apply,Finset.sum_apply,Finset.sum_apply,d,w_ofFn]
  apply eq_sub_of_add_eq
  refine Eq.trans ?_ he.symm
  refine congrArg (_ + ·) (Fintype.sum_equiv (finCongr (List.length_ofFn (f := J))) _ _ ?_)
  intro t
  rw [Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hh := w_ofFn R (Function.update J (Fin.cast (List.length_ofFn (f := J)) t) a)
  rw [Commute.update_word,Fin.val_cast] at hh
  simp only [Pi.mul_apply,List.get_eq_getElem,List.getElem_ofFn,finCongr_apply]
  rw [hh]
  rfl

theorem swap (A : List Slot) (a b : Slot) {l : List Slot} (hl : 4 ≤ l.length) :
    w.{u} (A ++ a::b::l) - w (A ++ b::a::l) =
    ∑ S : Fin A.length → Bool, ∑ t : Fin l.length, ∑ i, ∑ j,
      WeylArray.lorentz i j •
        (w (pick A S ++ [a,b,l.get t,j]) * w (pick A (opposite S) ++ l.set t.val i)) := by
  funext R p
  have h := Commute.adjacent R.C.atlas R.C.metric.toSmoothMetric isOpen_univ
    (mem_univ p) (R.C.frame p) A a b hl
  rw [inverse_eq] at h
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
    w,jets,← mul_assoc]
  exact h

inductive Quadratic : ℕ → Field.{u} → Prop
  | zero (n : ℕ) : Quadratic n 0
  | prod {m n : ℕ} {f g : Field.{u}} :
      Poly false m f → Poly false n g → Quadratic (m+n) (f*g)
  | scale {n} {f : Field.{u}} (c : ℝ) : Quadratic n f → Quadratic n (c • f)
  | add {n} {f g : Field.{u}} : Quadratic n f → Quadratic n g → Quadratic n (f+g)

namespace Quadratic

variable {n : ℕ} {f : Field.{u}}

theorem poly (h : Quadratic n f) : Poly false (n+1) f := by
  induction h with
  | zero => exact .zero _
  | prod h k => exact h.mul k
  | scale c _ h => exact h.scale c
  | add _ _ h k => exact h.add k

theorem sum {ι : Type*} [Fintype ι] {F : ι → Field.{u}} (h : ∀ i, Quadratic n (F i)) :
    Quadratic n (∑ i, F i) := by
  classical
  suffices ∀ S : Finset ι, Quadratic n (∑ i ∈ S, F i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i S hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Quadratic

def Lower (q : ℕ) := ∀ n < q, ∀ l : List Slot, l.length = 4+n →
  Poly false (n+1) (w.{u} l)

theorem swap_error {q : ℕ} (h : Lower.{u} q) (A : List Slot) (a b : Slot)
    (l : List Slot) (hl : 4 ≤ l.length) (hq : A.length+2+l.length = 4+q) :
    Quadratic q (w.{u} (A ++ a::b::l) - w (A ++ b::a::l)) := by
  rw [swap _ _ _ hl]
  refine Quadratic.sum fun S => Quadratic.sum fun t => Quadratic.sum fun i =>
    Quadratic.sum fun j => Quadratic.scale _ ?_
  let P := pick A S
  let Q := pick A (opposite S)
  have he : P.length + Q.length = A.length := Commute.pick_length A S
  have hP := h P.length (by omega) (P ++ [a,b,l.get t,j]) (by simp; omega)
  have hQ := h (Q.length + l.length - 4) (by omega) (Q ++ l.set t.val i) (by simp; omega)
  have H := Quadratic.prod hP hQ
  rw [show P.length+1+(Q.length + l.length - 4+1) = q by omega] at H
  exact H

end Curvature.Registration.Prefix.Slots
