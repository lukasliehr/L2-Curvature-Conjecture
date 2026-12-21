import Curvature.Registration.Prefix.Slots.Slices
import Curvature.Registration.Prefix.Slots.Numerical

/-!
# Uniform strong and weak remainder bounds for scalar entries

Lemma 130.13 (`jet:slot`). Keep the four values of the specified
letter simultaneous. The skew representation also keeps all entries
of the alternating pair simultaneous. At order zero the original
weak bound is applied to a restriction of the signed Cartan error.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Connection (Mat)
open Harmonic (X)
open Temporal (Model)
open Curvature.Terminal (Word)
open Prefix (errorDerivative)
open Prefix.Slots (onSlice residual TA)
universe u v w z a b

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
    (I : Family.Base W F A)


namespace Prefix.Slots

open Jets (Majorants Coefficients)
local notation "A₄" => 𝓡∂ 4

def constant (L C : ℝ) := max 1 (max L C)

theorem constant_ge (L C : ℝ) : 1 ≤ constant L C := le_max_left _ _

theorem Controls.estimate {j n : ℕ} {D : ℕ → ℝ} {C₀ C L U : ℝ} {f : Field.{a}}
    (h : Controls n (constant L C) U f)
    (hD : Majorants j D (F.C' * η) L) (hc : Coefficients I j D C₀ C)
    (hn : 1 ≤ n) (hj : n < j) : I.scalar3 (f I.cap.R) ≤ ENNReal.ofReal (U * D n) := by
  rw [Family.Base.scalar3,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  have hL : L ≤ constant L C := (le_max_left _ _).trans (le_max_right _ _)
  have hC : C ≤ constant L C := (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [I.slice_estimates hD hc hn hj hL hC] with t ht
  rw [enorm_eq_self]
  exact h.2 _ _ _ _ ht

theorem free_estimate (j : ℕ) (L C : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
      {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
      (I : Family.Base W F A) (D : ℕ → ℝ) (C₀ : ℝ),
      Majorants j D (F.C' * η) L → Coefficients I j D C₀ C →
      ∀ (P Q : List Slot) (n : ℕ), P.length+1+Q.length = n → n < j →
      ∀ a b c e : Slot, ∃ U : Index n → ℝ, (∀ h, |U h| ≤ B) ∧ ∀ i : Slot,
        let r := (w (P ++ i::(Q ++ [a,b,c,e])) - lead U i) I.cap.R
        SmoothScalar A₄ r ∧ I.scalar3 r ≤ ENNReal.ofReal (B * D n) := by
  obtain ⟨B,hB,h⟩ := free_numeric.{a} j (constant_ge L C)
  refine ⟨B,hB,?_⟩
  intro c s cStar Cext M η K v₀ F W A I D C₀ hD hc P Q n hn hj a b c e
  obtain ⟨U,hu,hU⟩ := h P Q n hn hj a b c e
  exact ⟨U,hu,fun i => ⟨(hU i).1 _,Controls.estimate I (hU i) hD hc (by omega) hj⟩⟩

theorem skew_estimate (j : ℕ) (L C : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
      {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
      (I : Family.Base W F A) (D : ℕ → ℝ) (C₀ : ℝ),
      Majorants j D (F.C' * η) L → Coefficients I j D C₀ C →
      ∀ (J : List Slot) (n : ℕ), J.length = n → n < j →
      ∃ U : SkewCoeffs n, (∀ b c e h, |U b c e h| ≤ B) ∧ ∀ a b c e : Slot,
        let r := (w (J ++ [a,b,c,e]) - skewLead U a b c e) I.cap.R
        SmoothScalar A₄ r ∧ (1 ≤ n → I.scalar3 r ≤ ENNReal.ofReal (B*D n)) ∧
          (n = 0 → I.scalarWeak3 r ≤ ENNReal.ofReal (C₀ * (F.C' * η))) := by
  obtain ⟨B,hB,h⟩ := skew_numeric.{a} j (constant_ge L C)
  obtain ⟨V,hV⟩ := skew_zero.{a}
  obtain ⟨B₀,_,h₀⟩ := finite_upper (fun i : Slot × Slot × Slot × Index 0 =>
    |V i.1 i.2.1 i.2.2.1 i.2.2.2|)
  refine ⟨max B B₀,hB.trans (le_max_left _ _),?_⟩
  intro c s cStar Cext M η K v₀ F W A I D C₀ hD hc J n hn hj
  rcases Nat.eq_zero_or_pos n with rfl|hn'
  · have hh := List.length_eq_zero_iff.mp hn
    subst J
    refine ⟨V,fun b c e i => (h₀ (b,c,e,i)).trans (le_max_right _ _),?_⟩
    intro a b c e
    dsimp only [List.nil_append]
    rw [hV]
    exact ⟨signedZ_smooth _ _ _ _ _,fun h => by omega,
      fun _ => (I.weak_remainder a b c e).trans hc.Z⟩
  · obtain ⟨U,hu,hU⟩ := (h J n hn hn' hj).mono (le_max_left B B₀)
    exact ⟨U,hu,fun a b c e => ⟨(hU a b c e).1 _,fun _ =>
      Controls.estimate I (hU a b c e) hD hc hn' hj,fun h => by omega⟩⟩

end Prefix.Slots
end Curvature.Registration
