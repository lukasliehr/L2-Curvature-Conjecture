import Curvature.Terminal.Slots.Word.Letters
import Curvature.Terminal.Slots.Derivative.Expression
import Curvature.Terminal.Slots.OrderZero.Cases
import Curvature.Registration.Prefix.Commute.Vacuum

/-!
# Universal frame identities used in the slot recursion

For `init:slots` record all the numerical entries in one spatial
orthonormal basis and its adapted ambient basis. The spatial rule
requires an equality on a whole family of such evaluations before it
can be differentiated. This avoids inferring any derivative identity
from equality at a single point.
-/

open Module Set
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions
open Registration.Prefix.Commute (Word Jet block inverse entries opposite pick pre action distribute)
open DivCurl.MaximalVacuum (slotEmbedding)
open Registration.Prefix

structure State where
  input : Inputs
  jet : Jet
  initial : Equations input (block jet [])
  vacuum : Commute.Vacuum WeylArray.lorentz jet
  adjacent : ∀ (A : Word) (a b : Slot) (l : Word), 4 ≤ l.length →
    jet (A ++ a::b::l) - jet (A ++ b::a::l) =
      distribute A fun P Q => action WeylArray.lorentz (pre P jet) (pre Q jet) a b l

def State.correction (z : State) (i : Spatial) (w : Word) (j : ℕ) : ℝ :=
  Fin.cases (∑ l : Spatial, Inputs.second z.input i l * z.jet (w.set j l.succ))
    (fun a => Inputs.second z.input i a * z.jet (w.set j 0)) (w.getD j 0)

def State.extra (z : State) (i : Spatial) (w : Word) :=
  ∑ j : Fin w.length, z.correction i w j.val

def SpatialRule (D : Set State) : Prop :=
  ∀ (q : ℕ) (τ : Finset (Fin (4+q))) (e : Expression (4+q-τ.card) (q+2)),
    (∀ z ∈ D, ∀ I, value z.input e I = z.jet (List.ofFn (slotEmbedding τ I))) →
    ∀ z ∈ D, ∀ i : Spatial, ∀ I, let w := List.ofFn (slotEmbedding τ I)
      z.jet (i.succ::w) = value z.input (Syntax.derivative e) (Fin.cons i I) + z.extra i w

abbrev Sample := {z : State // ∃ D, SpatialRule D ∧ z ∈ D}

def inputs (p : Sample) := p.val.input

def observed (W : Pattern) (p : Sample) (ρ : Values) := p.val.jet (plug ρ W)

def Captures (q : ℕ) (W : Pattern) := Has inputs (q+2) (names W) (observed W)

def Order (q : ℕ) := ∀ W : Pattern, W.length = 4+q → Captures q W

theorem order_expr {q : ℕ} (h : Order q) (τ : Finset (Fin (4+q))) :
    ∃ e : Expression (4+q-τ.card) (q+2), ∀ p : Sample, ∀ I,
      value (inputs p) e I = p.val.jet (List.ofFn (slotEmbedding τ I)) := by
  let a := @Fin.val (4+q-τ.card)
  obtain ⟨e,he⟩ := h (template τ a) (template_length _ _) a (names_template _ _)
  refine ⟨e,fun p I => ?_⟩
  let ρ := Function.extend a I (fun _ => 0)
  have he' : ρ ∘ a = I := funext (Fin.val_injective.extend_apply I (fun _ => 0))
  have hh := he p ρ
  rw [observed,plug_template,he'] at hh
  exact hh

theorem order_base : Order 0 := by
  intro W hW
  obtain ⟨τ,J,rfl⟩ := decompose W hW
  obtain ⟨e,he⟩ := order_zero τ
  refine realize J (names_template _ _) e (fun x ρ => ?_)
  rw [observed,plug_template]
  refine (he x.val.initial _).trans ?_
  let f := slotEmbedding τ (ρ ∘ J)
  change x.val.jet [f 0,f 1,f 2,f 3] = x.val.jet (List.ofFn f)
  rw [show List.ofFn f = [f 0,f 1,f 2,f 3] by simp [List.ofFn_succ]]

theorem head_rule {q : ℕ} (h : Order q) (W : Pattern) (hW : W.length = 4+q) (a : ℕ) :
    Has inputs (q+3) (a::names W) (fun p ρ =>
      observed (some a::W) p ρ - p.val.extra (ρ a) (plug ρ W)) := by
  obtain ⟨τ,J,rfl⟩ := decompose W hW
  obtain ⟨e,he⟩ := order_expr h τ
  refine realize (Fin.cons a J) (by
    simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    exact (names_template τ J).cons a) (Syntax.derivative e) (fun x ρ => ?_)
  obtain ⟨D,hD,hx⟩ := x.property
  have H := hD q τ e (fun z hz => he ⟨z,D,hD,hz⟩) x.val hx (ρ a) (ρ ∘ J)
  have he' : ρ ∘ Fin.cons a J = Fin.cons (ρ a) (ρ ∘ J) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [observed,plug_cons,mark,plug_template,he']
  exact (eq_sub_iff_add_eq.mpr H.symm)

end Curvature.Terminal.Slots
