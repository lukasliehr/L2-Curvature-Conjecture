import Curvature.Registration.Prefix.Slots.Cost

/-!
# Weighted products in the strong error

For `jet:slot`, every ordinary factor can be put in L⁶ or L∞,
and the temporal factor is put in L⁶. The final product therefore
uses exactly two L⁶ factors. All other factors cost their full weight.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


open MeasureTheory

variable {f : Field.{u}} {m n : ℕ}

theorem Poly.cost (h : Poly true n f) : Cost n 6 f ∧ Cost (n+1) ⊤ f := by
  induction h with
  | zero => exact ⟨Cost.zero _ _,Cost.zero _ _⟩
  | entry w a b c =>
    exact ⟨fun K hk => ⟨K,zero_le_one.trans hk,fun _ _ _ _ _ hs hn => hs.low _ hn w a b c⟩,
      fun K hk => ⟨K,zero_le_one.trans hk,fun _ _ _ _ _ hs hn => hs.high _ hn w a b c⟩⟩
  | add h k h' k' =>
    exact ⟨Cost.add (by norm_num) h'.1 k'.1 h.smooth k.smooth,
      Cost.add le_top h'.2 k'.2 h.smooth k.smooth⟩
  | scale c _ h => exact ⟨h.1.scale c,h.2.scale c⟩
  | @mul m n f g h k hh hk =>
    have h₁ := Cost.mul (r := 6) hh.2 hk.1 h.smooth k.smooth
    have h₂ := Cost.mul (r := ⊤) hh.2 hk.2 h.smooth k.smooth
    rw [show m+1+n = m+n+1 by omega] at h₁
    rw [show m+1+(n+1) = m+n+1+1 by omega] at h₂
    exact ⟨h₁,h₂⟩

theorem Mixed.cost (h : Mixed n f) : Cost n 6 f := by
  induction h with
  | ordinary h => exact h.cost.1
  | temporal w i j k =>
    exact fun K hk => ⟨K,zero_le_one.trans hk,
      fun _ _ _ _ _ hs hn => hs.temporal _ hn w i j k⟩
  | add h k h' k' => exact Cost.add (by norm_num) h' k' h.smooth k.smooth
  | scale c _ h => exact h.scale c
  | @mul m n f g h k ih =>
    have hh := Cost.mul (r := 6) h.cost.2 ih h.smooth k.smooth
    rw [show m+1+n = m+n+1 by omega] at hh
    exact hh

theorem Error.cost (h : Error n f) (hn : 1 ≤ n) : Cost n 3 f := by
  induction h with
  | zero => exact Cost.zero _ _
  | linear a w i j k =>
    exact fun K hk => ⟨K,zero_le_one.trans hk,
      fun _ _ _ _ _ hs hu => hs.linear _ hn hu w a i j k⟩
  | product h k =>
    letI : ENNReal.HolderTriple 6 6 3 := (Regional.Background.triples 6).1
    exact Cost.mul h.cost k.cost h.smooth k.smooth
  | add h k h' k' => exact Cost.add (by norm_num) (h' hn) (k' hn) h.smooth k.smooth
  | scale c _ h => exact (h hn).scale c

end Curvature.Registration.Prefix.Slots
