import Curvature.Registration.Prefix.Source.Weak
import Curvature.Registration.Prefix.Source.Leading
import Curvature.Registration.Prefix.Slots.Bounds

/-!
# Simultaneous expansions for both contracted lists

Use the constants through order j once. Each error is measured by
the same weak L³ norm, since a strong bound also controls this norm.
The index-zero budget is exactly the registered small parameter.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Family (Base)
open Commute (Word)
open Jets (Majorants Coefficients)
open Slots (Index SkewCoeffs skewLead lead)
universe u v w z a b

variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

structure Expansions (j : ℕ) (D : ℕ → ℝ) (B : ℝ) : Prop where
  free : ∀ P Q : Word, ∀ n : ℕ, P.length+1+Q.length = n → n < j →
    ∀ a b c d : Slot, ∃ U : Index n → ℝ, (∀ k, |U k| ≤ B) ∧ ∀ i : Slot,
      let r := fun x => entry I.cap.R (P ++ i::(Q ++ [a,b,c,d])) x - lead U i I.cap.R x
      Continuous r ∧ I.scalarWeak3 r ≤ ENNReal.ofReal B * ENNReal.ofReal (D n)
  skew : ∀ P : Word, ∀ n : ℕ, P.length = n → n < j →
    ∃ U : SkewCoeffs n, (∀ b c d k, |U b c d k| ≤ B) ∧ ∀ a b c d : Slot,
      let r := fun x => entry I.cap.R (P ++ [a,b,c,d]) x - skewLead U a b c d I.cap.R x
      Continuous r ∧ I.scalarWeak3 r ≤ ENNReal.ofReal B * ENNReal.ofReal (D n)

theorem expansions (j : ℕ) (L C₀ C : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
      {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
      (I : Base W F A) (D : ℕ → ℝ),
      Majorants j D (F.C' * η) L → Coefficients I j D C₀ C → Expansions I j D B := by
  obtain ⟨B,hB,hf⟩ := Slots.free_estimate.{u,v,w,z,a,b} j L C
  obtain ⟨E,hE,hs⟩ := Slots.skew_estimate.{u,v,w,z,a,b} j L C
  let T := max B (max E C₀)
  have hb : B ≤ T := le_max_left ..
  have he : E ≤ T := le_trans (le_max_left ..) (le_max_right ..)
  have h₀ : C₀ ≤ T := le_trans (le_max_right ..) (le_max_right ..)
  refine ⟨T,hB.trans hb,?_⟩
  intro cfg s cStar Cext M η K v₀ F W A I D hD hC
  have lift {f : I.cap.R.M → ℝ} {r : ℝ} {n : ℕ} (hr : 0 ≤ r) (ht : r ≤ T)
      (hc : Continuous f) (hn : I.scalar3 f ≤ ENNReal.ofReal (r * D n)) :
      I.scalarWeak3 f ≤ ENNReal.ofReal T * ENNReal.ofReal (D n) := by
    refine (weak_of_strong I hc).trans (hn.trans ?_)
    rw [ENNReal.ofReal_mul hr]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ht) _
  constructor
  · intro P Q n hn hj a b c d
    obtain ⟨U,hU,hu⟩ := hf I D C₀ hD hC P Q n hn hj a b c d
    refine ⟨U,fun k => (hU k).trans hb,fun i => ?_⟩
    exact ⟨(hu i).1.mdifferentiable.continuous,
      lift (zero_le_one.trans hB) hb (hu i).1.mdifferentiable.continuous (hu i).2⟩
  · intro P n hn hj
    obtain ⟨U,hU,hu⟩ := hs I D C₀ hD hC P n hn hj
    refine ⟨U,fun b c d k => (hU b c d k).trans he,fun a b c d => ?_⟩
    have hc := (hu a b c d).1.mdifferentiable.continuous
    refine ⟨hc,?_⟩
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · refine (hu a b c d).2.2 rfl |>.trans ?_
      rw [hD.zero,ENNReal.ofReal_mul hC.low_pos.le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h₀) _
    · exact lift (zero_le_one.trans hE) he hc ((hu a b c d).2.1 hp)

end Curvature.Registration.Prefix.Source
