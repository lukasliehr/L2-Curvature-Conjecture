import Curvature.Registration.Prefix.Source.Action.Crossed
import Curvature.Registration.Prefix.Source.Action.Projection

/-!
# Bounding the second commuted list

Steps 1–4 of `jet:source`. A derivative word of length n has at
most n possible crossing positions. At each one, the prefix has at
most 2^n indexed splittings, retaining the order in both factors.
In particular the highest represented order always pairs with
the undifferentiated curvature in the first factor.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.Prefix.Source
open Commute (Word crossed pre actionList distribute pick opposite)
open WeylArray (lorentz)

def branchCost (n : ℕ) : ℝ≥0∞ :=
  2 ^ n * (‖(2:ℝ)‖ₑ * (((n+4:ℕ):ℝ≥0∞) * 4))

def actionCost (n : ℕ) : ℝ≥0∞ := n * branchCost n

theorem actionCost_finite (n : ℕ) : actionCost n < ⊤ := by
  unfold actionCost branchCost
  finiteness

variable (R : UnitSlab true) (μ : Measure R.M) (n : ℕ) {H : ℝ≥0∞}

theorem branch_bound (he : ContractBound R μ n H) (A E : Word)
    (hE : 4 ≤ E.length) (h : A.length + 1 + E.length = n + 4) (b : Slot) :
    Bound μ (fun x => distribute A fun P Q =>
      crossed lorentz (pre P (Slots.jets R x)) (pre Q (Slots.jets R x)) b E)
      (branchCost n * H) := by
  have ht (S : Fin A.length → Bool) :=
    crossed_bound R μ n he (pick A S) (pick A (opposite S)) E hE
      (by have := Commute.pick_length A S; omega) b
  refine (Bound.uniform ht).mono ?_
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_left (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (by omega : A.length ≤ n)) _).trans_eq ?_
  unfold branchCost
  simp only [mul_assoc]

theorem action_prefix (he : ContractBound R μ n H) (K : Word) (hK : K.length = 4)
    (A J : Word) (h : A.length + J.length = n) :
    Bound μ (fun x => actionList lorentz (Slots.jets R x) K A J)
      (J.length * branchCost n * H) := by
  induction J generalizing A with
  | nil => simp only [actionList]; exact Bound.zero
  | cons b J ih =>
    rw [List.length_cons] at h
    have hu := branch_bound R μ n he A (J ++ K)
      (by simp [hK]) (by rw [List.length_append,hK]; omega) b
    have hv := ih (A ++ [b]) (by simp; omega)
    simp only [actionList,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (hu.add hv).mono (le_of_eq ?_)
    ring

theorem action_bound
    (he : ∀ (l P Q : Word), l.length + (P.length+1+Q.length) = n →
      ∀ b c d a' b' c' d' : Slot,
        Bound μ (contract R l b c d (fun i => entry R (P ++ i::(Q ++ [a',b',c',d'])))) H)
    (J : Word) (hJ : J.length = n) (a b c d : Slot) :
    Bound μ (fun x => actionList lorentz (Slots.jets R x) [a,b,c,d] [] J)
      (actionCost n * H) := by
  simpa only [actionCost,hJ] using action_prefix R μ n he [a,b,c,d] rfl [] J (by simp [hJ])

end Curvature.Registration.Prefix.Source
