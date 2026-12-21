import Curvature.Terminal.Slots.Derivative.Layout
import Mathlib.Data.List.FinRange

/-!
# Naming the free slots of a contraction

For `init:slots` use arbitrary natural numbers as names while moving
arguments between factors. Names may be repeated. A list permutation
induces an actual bijection of slot positions. Only after selecting
that bijection do we specialize the spatial indices.
-/

open Module Set
noncomputable section

namespace Curvature.Terminal.Slots
open Tensor.WeightedContractions
open scoped List

abbrev Names := List ℕ
abbrev Values := ℕ → Spatial

private theorem indices_perm {l r : Names} (h : l.Perm r) :
    ∃ π : Fin l.length ≃ Fin r.length, ∀ i, r.get (π i) = l.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons a h ih =>
    obtain ⟨π,hπ⟩ := ih
    refine ⟨Syntax.lift π,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => simp [Syntax.lift]
    | succ i => simpa [Syntax.lift] using hπ i
  | swap a b l =>
    refine ⟨Equiv.swap 0 (0 : Fin (l.length+1)).succ,?_⟩
    intro i
    change Fin (l.length+2) at i
    cases i using Fin.cases with
    | zero => rw [Equiv.swap_apply_left]; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [Equiv.swap_apply_right]; rfl
      | succ i => rw [Equiv.swap_apply_of_ne_of_ne (by simp)
          (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))]; rfl
  | trans _ _ ih ih' =>
    obtain ⟨σ,hσ⟩ := ih
    obtain ⟨π,hπ⟩ := ih'
    exact ⟨σ.trans π,fun i => (hπ _).trans (hσ _)⟩

theorem tuple_perm {m n : ℕ} {a : Fin m → ℕ} {b : Fin n → ℕ}
    (h : (List.ofFn a).Perm (List.ofFn b)) :
    ∃ π : Fin m ≃ Fin n, ∀ i, b (π i) = a i := by
  obtain ⟨π,hπ⟩ := indices_perm h
  let e := (finCongr (List.length_ofFn (f := a)).symm).trans
    (π.trans (finCongr (List.length_ofFn (f := b))))
  refine ⟨e,fun i => ?_⟩
  have hh := hπ (Fin.cast (List.length_ofFn (f := a)).symm i)
  simpa only [e,Equiv.trans_apply,finCongr_apply,List.get_ofFn,Fin.cast_cast,Fin.cast_refl] using! hh

variable {P : Type*} {A : P → Inputs} {w v : ℕ} {l r : Names} {f g : P → Values → ℝ}

/-- The list of free positions specifies multiplicity as well as order. -/
def Has (A : P → Inputs) (w : ℕ) (l : Names) (f : P → Values → ℝ) : Prop :=
  ∀ ⦃s : ℕ⦄ (a : Fin s → ℕ), l.Perm (List.ofFn a) →
    ∃ e : Expression s w, ∀ p ρ, value (A p) e (ρ ∘ a) = f p ρ

theorem realize {s : ℕ} (a : Fin s → ℕ) (h : l.Perm (List.ofFn a))
    (e : Expression s w) (he : ∀ p ρ, value (A p) e (ρ ∘ a) = f p ρ) : Has A w l f := by
  intro t b hb
  obtain ⟨π,hπ⟩ := tuple_perm (h.symm.trans hb)
  refine ⟨Syntax.perm π e,fun p ρ => ?_⟩
  rw [Syntax.value_perm,show (ρ ∘ b) ∘ π = ρ ∘ a from funext fun i => congrArg ρ (hπ i),he]

namespace Has

theorem at_list (h : Has A w l f) :
    ∃ e : Expression l.length w, ∀ p ρ, value (A p) e (ρ ∘ l.get) = f p ρ :=
  h l.get (by rw [List.ofFn_get])

theorem perm (h : Has A w l f) (hp : l.Perm r) : Has A w r f :=
  by intro _ a ha; exact h a (hp.trans ha)

theorem congr (h : Has A w l f) (he : ∀ p ρ, f p ρ = g p ρ) : Has A w l g :=
  (show f = g from funext fun p => funext (he p)) ▸ h

theorem weight (h : Has A w l f) (he : w = v) : Has A v l f := he ▸ h

theorem zero : Has A w l (fun _ _ => 0) := by intro _ _ _; exact ⟨[],fun _ _ => rfl⟩

theorem add (h : Has A w l f) (h' : Has A w l g) :
    Has A w l (fun p ρ => f p ρ + g p ρ) := by
  intro _ a ha
  obtain ⟨e,he⟩ := h a ha
  obtain ⟨e',he'⟩ := h' a ha
  exact ⟨e++e',fun p ρ => by rw [Syntax.value_append,he,he']⟩

theorem scale (h : Has A w l f) (c : ℝ) :
    Has A w l (fun p ρ => c * f p ρ) := by
  intro _ a ha
  obtain ⟨e,he⟩ := h a ha
  exact ⟨Syntax.scale c e,fun p ρ => by rw [Syntax.value_scale,he]⟩

theorem neg (h : Has A w l f) : Has A w l (fun p ρ => -f p ρ) :=
  (h.scale (-1)).congr fun _ _ => neg_one_mul _

theorem sub (h : Has A w l f) (h' : Has A w l g) :
    Has A w l (fun p ρ => f p ρ - g p ρ) :=
  (h.add h'.neg).congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem sum {ι : Type*} [Fintype ι] {F : ι → P → Values → ℝ}
    (h : ∀ i, Has A w l (F i)) : Has A w l (fun p ρ => ∑ i, F i p ρ) := by
  classical
  suffices hh : ∀ s : Finset ι, Has A w l (fun p ρ => ∑ i ∈ s, F i p ρ) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (A := A) (w := w) (l := l))
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem mul (h : Has A w l f) (h' : Has A v r g) :
    Has A (w+v) (l++r) (fun p ρ => f p ρ * g p ρ) := by
  obtain ⟨e,he⟩ := h.at_list
  obtain ⟨z,hz⟩ := h'.at_list
  refine realize (Fin.append l.get r.get) (by rw [List.ofFn_fin_append,List.ofFn_get,List.ofFn_get])
    (Syntax.mul e z) (fun p ρ => ?_)
  have hf : ρ ∘ Fin.append l.get r.get = Fin.append (ρ ∘ l.get) (ρ ∘ r.get) := by
    funext i
    induction i using Fin.addCases <;> simp
  rw [hf,Syntax.value_mul,he,hz]

theorem trace {a : ℕ} (h : Has A w (a::a::l) f) (ha : a ∉ l) :
    Has A w l (fun p ρ => ∑ i, f p (Function.update ρ a i)) := by
  obtain ⟨e,he⟩ := h (Fin.cons a (Fin.cons a l.get)) (by simp [List.ofFn_succ])
  refine realize l.get (by rw [List.ofFn_get]) (Syntax.pair e) (fun p ρ => ?_)
  rw [Syntax.value_pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he]
  apply congrArg
  funext k
  cases k using Fin.cases with
  | zero => simp
  | succ k =>
    cases k using Fin.cases with
    | zero => simp
    | succ k =>
      have hn : l.get k ≠ a := fun e => ha (e ▸ l.get_mem k)
      exact (Function.update_of_ne hn i ρ).symm

end Has
end Curvature.Terminal.Slots
