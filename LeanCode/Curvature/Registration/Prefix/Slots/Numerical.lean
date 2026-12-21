import Curvature.Registration.Prefix.Slots.Uniform
import Curvature.Registration.Prefix.Slots.Skew

/-!
# Uniform coefficients for simultaneous slot representations

For `jet:slot`, take suprema only over finite sets. The coefficient
choice is made on the space of fields on all references before the
slice data are introduced.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


abbrev Four := Slot × Slot × Slot × Slot

variable {K B B' : ℝ} {n : ℕ}

theorem finite_choice {α : Type*} [Finite α] (P : α → ℝ → Prop)
    (h : ∀ i, ∃ B, P i B) (hmono : ∀ i B B', B ≤ B' → P i B → P i B') :
    ∃ B, 1 ≤ B ∧ ∀ i, P i B := by
  choose b hb using h
  obtain ⟨B,hB,hb'⟩ := finite_upper b
  exact ⟨B,hB,fun i => hmono i _ _ (hb' i) (hb i)⟩

def Free (K B : ℝ) (P Q : List Slot) (a b c e : Slot) (n : ℕ) :=
  ∃ C : Index n → ℝ, (∀ h, |C h| ≤ B) ∧ ∀ i : Slot,
    Controls n K B (w.{u} (P ++ i::(Q ++ [a,b,c,e])) - lead C i)

theorem free_at (hK : 1 ≤ K) (P Q : List Slot) (a b c e : Slot)
    (hs : P.length+1+Q.length = n) : ∃ B, Free.{u} K B P Q a b c e n := by
  obtain ⟨C,h⟩ := represent_slot.{u} P Q a b c e hs
  obtain ⟨B,_,hB⟩ := joint_control hK (show 1 ≤ n by omega) h
  obtain ⟨U,_,hU⟩ := finite_upper (fun i => |C i|)
  exact ⟨max B U,C,fun i => (hU i).trans (le_max_right _ _),
    fun i => (hB i).mono (le_max_left _ _)⟩

theorem Free.mono {P Q : List Slot} {a b c e : Slot} (h : Free.{u} K B P Q a b c e n)
    (hBB : B ≤ B') : Free.{u} K B' P Q a b c e n := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,fun i => (hC i).trans hBB,fun i => (h i).mono hBB⟩

theorem free_numeric (j : ℕ) (hK : 1 ≤ K) :
    ∃ B, 1 ≤ B ∧ ∀ P Q : List Slot, ∀ n, P.length+1+Q.length = n → n < j →
      ∀ a b c e, Free.{u} K B P Q a b c e n := by
  let T (x : Short j × Short j × Four) (b : ℝ) :=
    Free.{u} K b x.1.val x.2.1.val x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
      (x.1.val.length+1+x.2.1.val.length)
  obtain ⟨B,hB,h⟩ := finite_choice T (fun x => free_at hK _ _ _ _ _ _ rfl)
    (fun _ _ _ hle hh => Free.mono hh hle)
  refine ⟨B,hB,?_⟩
  rintro P Q _ rfl hn a b c e
  exact h (⟨P,by omega⟩,⟨Q,by omega⟩,a,b,c,e)

def Alternating (K B : ℝ) (J : List Slot) (n : ℕ) :=
  ∃ C : SkewCoeffs n, (∀ b c e h, |C b c e h| ≤ B) ∧ ∀ a b c e,
    Controls n K B (w.{u} (J ++ [a,b,c,e]) - skewLead C a b c e)

theorem skew_at (hK : 1 ≤ K) (J : List Slot) (hJ : J.length = n) (hn : 1 ≤ n) :
    ∃ B, Alternating.{u} K B J n := by
  obtain ⟨C,h⟩ := skew_positive.{u} J hJ hn
  obtain ⟨B,_,hB⟩ := joint_control hK hn (fun i : Four => h i.1 i.2.1 i.2.2.1 i.2.2.2)
  obtain ⟨U,_,hU⟩ := finite_upper (fun i : Slot × Slot × Slot × Index n =>
    |C i.1 i.2.1 i.2.2.1 i.2.2.2|)
  exact ⟨max B U,C,fun b c e h => (hU (b,c,e,h)).trans (le_max_right _ _),
    fun a b c e => (hB (a,b,c,e)).mono (le_max_left _ _)⟩

theorem Alternating.mono {J : List Slot} (h : Alternating.{u} K B J n)
    (hBB : B ≤ B') : Alternating.{u} K B' J n := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,fun b c e i => (hC b c e i).trans hBB,fun a b c e => (h a b c e).mono hBB⟩

theorem skew_numeric (j : ℕ) (hK : 1 ≤ K) :
    ∃ B, 1 ≤ B ∧ ∀ J : List Slot, ∀ n, J.length = n → 1 ≤ n → n < j →
      Alternating.{u} K B J n := by
  let T (x : {l : Short j // 1 ≤ l.val.length}) (b : ℝ) :=
    Alternating.{u} K b x.val.val x.val.val.length
  obtain ⟨B,hB,h⟩ := finite_choice T (fun x => skew_at hK _ rfl x.property)
    (fun _ _ _ hle hh => Alternating.mono hh hle)
  refine ⟨B,hB,?_⟩
  rintro J _ rfl hn hj
  exact h ⟨⟨J,hj.le⟩,hn⟩

end Curvature.Registration.Prefix.Slots
