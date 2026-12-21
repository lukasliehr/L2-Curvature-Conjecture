import Curvature.Terminal.Slots.Word.Support
import Curvature.Registration.Prefix.Commute.Words

/-!
# Named words and the normal positions

For `init:slots` a letter is either the normal or a named spatial
input. Names preserve multiplicity in a contraction, while replacement
by a spatial summation index will use a fresh name.
-/

open Module Set
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor.WeightedContractions
open DivCurl.MaximalVacuum (slotEmbedding)
open Registration.Prefix.Commute (Word)

abbrev Letter := Option ℕ
abbrev Pattern := List Letter

def mark (ρ : Values) : Letter → Slot
  | none => 0
  | some i => (ρ i).succ

def plug (ρ : Values) (W : Pattern) : Word := W.map (mark ρ)

def names (W : Pattern) : Names := W.filterMap id

@[simp] theorem names_nil : names [] = [] := rfl
@[simp] theorem names_zero (W : Pattern) : names (none::W) = names W := rfl
@[simp] theorem names_cons (i : ℕ) (W : Pattern) : names (some i::W) = i :: names W := rfl
@[simp] theorem names_append (V W : Pattern) : names (V++W) = names V ++ names W :=
  List.filterMap_append

@[simp] theorem plug_nil (ρ : Values) : plug ρ [] = [] := rfl
@[simp] theorem plug_cons (ρ : Values) (x : Letter) (W : Pattern) :
    plug ρ (x::W) = mark ρ x :: plug ρ W := rfl
@[simp] theorem plug_append (ρ : Values) (V W : Pattern) :
    plug ρ (V++W) = plug ρ V ++ plug ρ W := List.map_append
@[simp] theorem plug_length (ρ : Values) (W : Pattern) : (plug ρ W).length = W.length :=
  List.length_map _

theorem plug_update (ρ : Values) {a : ℕ} (i : Spatial) {W : Pattern} (ha : a ∉ names W) :
    plug (Function.update ρ a i) W = plug ρ W := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    cases x with
    | none => rw [plug_cons,ih ha]; rfl
    | some x =>
      simp only [names_cons,List.mem_cons,not_or] at ha
      rw [plug_cons,ih ha.2,plug_cons,mark,Function.update_of_ne (Ne.symm ha.1)]
      rfl

theorem fresh (l : Names) : ∃ a : ℕ, a ∉ l := by
  obtain ⟨a,ha⟩ := l.toFinset.finite_toSet.exists_notMem
  exact ⟨a,by simpa using ha⟩

private theorem ofFn_perm {m n : ℕ} (π : Fin m ≃ Fin n) (w : Fin n → Letter) :
    (List.ofFn (w ∘ π)).Perm (List.ofFn w) := by
  have he : m = n := by simpa using Fintype.card_congr π
  subst m
  exact Equiv.Perm.ofFn_comp_perm π w

variable {s : ℕ}

def template (τ : Finset (Fin s)) (J : Fin (s-τ.card) → ℕ) : Pattern :=
  List.ofFn fun i => Sum.elim (fun _ => none) (some ∘ J) ((slotOrder τ).symm i)

@[simp] theorem template_length (τ : Finset (Fin s)) (J : Fin (s-τ.card) → ℕ) :
    (template τ J).length = s := List.length_ofFn

theorem plug_template (ρ : Values) (τ : Finset (Fin s)) (J : Fin (s-τ.card) → ℕ) :
    plug ρ (template τ J) = List.ofFn (slotEmbedding τ (ρ ∘ J)) := by
  rw [plug,template,List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  obtain ⟨a,rfl⟩ := (slotOrder τ).surjective i
  cases a <;> simp [slotEmbedding,mark]

theorem names_perm {u v : Pattern} (h : u.Perm v) : (names u).Perm (names v) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons a _ ih => cases a with
    | none => exact ih
    | some a => exact ih.cons _
  | swap a b l =>
    cases a <;> cases b <;> first | exact List.Perm.swap _ _ _ | exact List.Perm.refl _
  | trans _ _ ih ih' => exact ih.trans ih'

theorem names_template (τ : Finset (Fin s)) (J : Fin (s-τ.card) → ℕ) :
    (names (template τ J)).Perm (List.ofFn J) := by
  let f (i : Fin s) : Letter := Sum.elim (fun _ => none) (some ∘ J) ((slotOrder τ).symm i)
  let π := (finSumFinEquiv (m := τ.card) (n := s-τ.card)).symm.trans (slotOrder τ)
  have he : f ∘ π = Fin.append (fun _ : Fin τ.card => none) (some ∘ J) := by
    funext i
    induction i using Fin.addCases <;> simp [f,π]
  have hh := names_perm (ofFn_perm π f).symm
  have hn : ∀ n : ℕ, names (List.ofFn (fun _ : Fin n => none)) = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.ofFn_succ,names_zero]; exact ih
  have hs : ∀ l : List ℕ, names (l.map some) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons h t ih => rw [List.map_cons,names_cons,ih]
  rw [he,List.ofFn_fin_append,names_append,hn,List.nil_append,← List.map_ofFn,hs] at hh
  exact hh

theorem decompose (W : Pattern) (h : W.length = s) :
    ∃ (τ : Finset (Fin s)) (J : Fin (s-τ.card) → ℕ), W = template τ J := by
  subst s
  let τ := Finset.univ.filter fun i => W.get i = none
  let J := fun i : Fin (W.length - τ.card) => (W.get (slotOrder τ (.inr i))).getD 0
  refine ⟨τ,J,(List.ofFn_get W).symm.trans (congrArg List.ofFn (funext fun i => ?_))⟩
  obtain ⟨r,rfl⟩ := (slotOrder τ).surjective i
  rw [Equiv.symm_apply_apply]
  cases r with
  | inl i =>
    have h : slotOrder τ (.inl i) ∈ τ := τ.orderEmbOfFin_mem rfl i
    exact (Finset.mem_filter.mp h).2
  | inr i =>
    have h : slotOrder τ (.inr i) ∈ τᶜ := τᶜ.orderEmbOfFin_mem (spatial_card τ) i
    have hh : W.get (slotOrder τ (.inr i)) ≠ none := fun h' =>
      Finset.mem_compl.mp h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
    change W.get (slotOrder τ (.inr i)) = some (J i)
    unfold J
    cases he : W.get (slotOrder τ (.inr i)) with
    | none => exact (hh he).elim
    | some _ => rfl

end Curvature.Terminal.Slots
