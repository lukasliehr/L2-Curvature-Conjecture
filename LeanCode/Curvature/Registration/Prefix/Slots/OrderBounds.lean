import Curvature.Registration.Prefix.Slots.Numerical

/-!
# Coefficients depending only on the derivative order

For `jet:slot`, extract the numerical coefficients prior to specifying
any analytical constants. Each resulting positive-order remainder is
an `Error`, so its slice estimate holds for every admissible choice of
the majorant and coefficient tests.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


private abbrev Request (n : ℕ) :=
  {p : Short n × Short n × Four // p.1.val.length+1+p.2.1.val.length = n}

theorem free_coefficients (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ P Q : List Slot, P.length+1+Q.length = n →
      ∀ a b c e : Slot, ∃ U : Index n → ℝ,
        (∀ h, |U h| ≤ B) ∧ ∀ i, Error n (w.{u} (P ++ i::(Q ++ [a,b,c,e])) - lead U i) := by
  choose U hu using fun x : Request n =>
    represent_slot.{u} x.val.1.val x.val.2.1.val x.val.2.2.1 x.val.2.2.2.1 x.val.2.2.2.2.1
      x.val.2.2.2.2.2 x.property
  obtain ⟨B,hB,h⟩ := finite_upper (fun x : Request n × Index n => |U x.1 x.2|)
  refine ⟨B,hB,?_⟩
  intro P Q he a b c e
  let r : Request n := ⟨(⟨P,by omega⟩,⟨Q,by omega⟩,a,b,c,e),he⟩
  exact ⟨U r,fun i => h (r,i),hu r⟩

theorem skew_coefficients (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ J : List Slot, J.length = n →
      ∃ U : SkewCoeffs n, (∀ b c e h, |U b c e h| ≤ B) ∧ ∀ a b c e,
        let r := w.{u} (J ++ [a,b,c,e]) - skewLead U a b c e
        (1 ≤ n → Error n r) ∧ (n = 0 → r = signedZ a b c e) := by
  have hc (x : {l : List Slot // l.length = n}) :
      ∃ U : SkewCoeffs n, ∀ a b c e,
        let r := w.{u} (x.val ++ [a,b,c,e]) - skewLead U a b c e
        (1 ≤ n → Error n r) ∧ (n = 0 → r = signedZ a b c e) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · obtain ⟨U,hU⟩ := skew_zero.{u}
      refine ⟨U,fun a b c e => ⟨fun h => by omega,fun _ => ?_⟩⟩
      rw [List.length_eq_zero_iff.mp x.property,List.nil_append]
      exact hU _ _ _ _
    · obtain ⟨U,hU⟩ := skew_positive.{u} x.val x.property hn
      exact ⟨U,fun a b c e => ⟨fun _ => hU _ _ _ _,fun h => by omega⟩⟩
  choose U hu using hc
  letI : Finite {l : List Slot // l.length = n} := (List.finite_length_eq Slot n).to_subtype
  obtain ⟨B,hB,h⟩ := finite_upper (fun x :
    {l : List Slot // l.length = n} × Slot × Slot × Slot × Index n =>
      |U x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2|)
  exact ⟨B,hB,fun J hJ => ⟨U ⟨J,hJ⟩,fun b c e i => h (⟨J,hJ⟩,b,c,e,i),hu ⟨J,hJ⟩⟩⟩

theorem index_count (n : ℕ) : Fintype.card (Index n) = 3^n * Fintype.card Jets.AtomIndex := by
  simp [Index,Word,Spatial]

end Curvature.Registration.Prefix.Slots
