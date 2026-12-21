import Curvature.Registration.Prefix.Source.Expansions

/-!
# The free derivative slot in the second list

The paired derivative is contracted against the first curvature
position after the entire spatial and temporal derivative prefix
of the other factor. Its multiplier is common to every direction.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Family (Base)
open Commute (Word)
open WeylArray (sign)
open Jets (Atoms sliceFactor)
open Slots (Index SkewCoeffs skewLead lead)

variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

def term (D : ℕ → ℝ) (n q : ℕ) :=
  ENNReal.ofReal (D (n+1)) * I.Gq q + ENNReal.ofReal (D n) * I.Y (q+1)

def errorCost (F : FamilyConstants) (ME B : ℝ) := 4 * (ENNReal.ofReal B * sliceFactor F ME)

theorem errorCost_finite (F : FamilyConstants) (ME B : ℝ) : errorCost F ME B < ⊤ := by
  have := Jets.sliceFactor_lt_top F ME
  unfold errorCost
  finiteness

def freeCost (F : FamilyConstants) (ME : ℝ) (j : ℕ) (B C : ℝ) :=
  leadingCost j B C + errorCost F ME B

theorem freeCost_finite (F : FamilyConstants) (ME : ℝ) (j : ℕ) (B C : ℝ) :
    freeCost F ME j B C < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨leadingCost_finite ..,errorCost_finite ..⟩

variable {N : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F N.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} {i : ι} {D : ℕ → ℝ} {B C : ℝ}

universe r
structure Tests (N : NormalizedInput s cStar Cext M η)
    (P : Family.Registered W F N.toSignedReference ι) (i : ι)
    (j : ℕ) (ηE ME : ℝ) (D : ℕ → ℝ) (B C : ℝ) where
  setting : Jets.Setting N P j ηE ME
  expansion : Expansions (P.I i) j D B
  atoms : Atoms.{_,_,_,_,_,_,r} (P.I i) j D C

namespace Tests

variable (T : Tests N P i j ηE ME D B C) (l : Word) (b c d : Slot)

include T

theorem lead_bound {n : ℕ} (hn : n < j) {U : Index n → ℝ} (hU : ∀ k, |U k| ≤ B) :
    Bound (measure (P.I i))
      (contract (P.I i).cap.R l b c d (fun m => lead U m (P.I i).cap.R))
      (leadingCost j B C * term (P.I i) D n l.length) :=
  (leading _ T.atoms hn l b c d hU).mono (mul_le_mul_right le_self_add _)

theorem errors {n : ℕ} {r : Slot → (P.I i).cap.R.M → ℝ}
    (hr : ∀ a, Continuous (r a) ∧ (P.I i).scalarWeak3 (r a) ≤
      ENNReal.ofReal B * ENNReal.ofReal (D n)) :
    Bound (measure (P.I i)) (contract (P.I i).cap.R l b c d r)
      (errorCost F ME B * term (P.I i) D n l.length) := by
  let R := (P.I i).cap.R
  have he (a : Slot) : Bound (measure (P.I i))
      (fun p => multiplier R l b c d a p * r a p)
      (ENNReal.ofReal B * ENNReal.ofReal (D n) *
        (sliceFactor F ME * (P.I i).Y (l.length+1))) := by
    refine ((remainder T.setting i l a b c d (hr a).1 (hr a).2).signed a).congr ?_
    intro x
    unfold multiplier
    ring
  refine (Bound.four he).mono (le_trans ?_ (mul_le_mul_right le_add_self _))
  unfold errorCost
  exact le_of_eq (by ac_rfl)

theorem free (A Q : Word) {n : ℕ} (h : A.length+1+Q.length = n)
    (hn : n < j) (a' b' c' d' : Slot) :
    Bound (measure (P.I i))
      (contract (P.I i).cap.R l b c d
        (fun m => entry (P.I i).cap.R (A ++ m::(Q ++ [a',b',c',d']))))
      (freeCost F ME j B C * term (P.I i) D n l.length) := by
  let R := (P.I i).cap.R
  obtain ⟨U,hU,hu⟩ := T.expansion.free A Q n h hn a' b' c' d'
  let r (a : Slot) (p : R.M) := entry R (A ++ a::(Q ++ [a',b',c',d'])) p - lead U a R p
  rw [freeCost,add_mul]
  refine ((T.lead_bound l b c d hn hU).add (T.errors l b c d (n := n) (r := r) hu)).congr ?_
  intro p
  unfold contract
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by unfold r; ring

end Tests
end Curvature.Registration.Prefix.Source
