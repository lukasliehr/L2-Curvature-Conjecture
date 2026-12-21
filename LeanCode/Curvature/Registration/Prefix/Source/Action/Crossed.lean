import Curvature.Registration.Prefix.Source.Leading
import Curvature.Registration.Prefix.Slots.JetPolynomial

/-!
# The paired derivative in a commutator term

For `jet:source`, the inverse metric first pairs the free derivative
against the first curvature slot in the other factor. Only the three
remaining indices of that curvature block stay fixed. The replaced
letter in the second factor can be in either its derivative prefix
or its curvature block.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.Prefix.Source
open Commute (Word crossed pre)
open WeylArray (lorentz sign)

variable (R : UnitSlab true) (μ : Measure R.M) (n : ℕ) {H : ℝ≥0∞}

/-- One simultaneous bound, with the paired derivative after `P`. -/
def ContractBound (H : ℝ≥0∞) : Prop :=
  ∀ (l P Q : Word), l.length + (P.length+1+Q.length) = n →
    ∀ b c d a' b' c' d' : Slot,
      Bound μ (contract R l b c d (fun i => entry R (P ++ i::(Q ++ [a',b',c',d'])))) H

theorem crossed_eq (l P E : Word) (b : Slot) (x : R.M) :
    crossed lorentz (pre l (Slots.jets R x)) (pre P (Slots.jets R x)) b E =
      2 * ∑ t : Fin E.length, ∑ i, sign i *
        contract R l b (E.get t) i (fun m => entry R (P ++ m::E.set t.val i)) x := by
  simp only [crossed,lorentz,Matrix.diagonal_apply,ite_mul,zero_mul,
    Fintype.sum_ite_eq]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [contract,Finset.mul_sum,multiplier]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold entry Slots.jets pre
  ring

variable (he : ContractBound R μ n H)
include he

theorem crossed_bound (l P E : Word) (hE : 4 ≤ E.length)
    (h : l.length + (P.length + 1 + E.length) = n + 4) (b : Slot) :
    Bound μ (fun x => crossed lorentz (pre l (Slots.jets R x)) (pre P (Slots.jets R x)) b E)
      (‖(2:ℝ)‖ₑ * (((n+4:ℕ):ℝ≥0∞) * (4 * H))) := by
  have ht (t : Fin E.length) (i : Slot) :
      Bound μ (fun x => sign i *
        contract R l b (E.get t) i (fun m => entry R (P ++ m::E.set t.val i)) x) H := by
    obtain ⟨Q,a',b',c',d',hQ⟩ := Slots.separate (E.set t.val i) (by rwa [List.length_set])
    rw [hQ]
    have hn := congrArg List.length hQ
    simp only [List.length_set,List.length_append,List.length_cons,List.length_nil] at hn
    exact (he l P Q (by omega) b (E.get t) i a' b' c' d').signed i
  have hh := (Bound.uniform (fun t => Bound.four (ht t))).scale 2
  refine (hh.congr (fun x => (crossed_eq R l P E b x).symm)).mono ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr (by omega)) _) _

end Curvature.Registration.Prefix.Source
