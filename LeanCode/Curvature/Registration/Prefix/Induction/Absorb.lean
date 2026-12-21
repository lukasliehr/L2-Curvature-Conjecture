import Curvature.Registration.Prefix.Induction.Lower

/-!
# Absorbing the top derivative separately on each patch

Lemma 130.18 (`st:fd195-2:induction`), Step 1. The energy of
one member is finite before absorption. At positive orders above
one, the unique term containing the top budget tests the zeroth
flux. The first order uses the separate base source bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.Prefix.Induction

theorem absorb_finite {Y W c : ℝ≥0∞} (hy : Y < ⊤) (hc : 2*c ≤ 1) (h : Y ≤ W + c*Y) :
    Y ≤ 2*W := by
  apply ENNReal.le_of_add_le_add_left hy.ne
  rw [← two_mul,add_comm]
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add le_rfl (mul_le_of_le_one_left zero_le hc)

theorem member_estimate {Y I X B ρ A E S : ℝ≥0∞}
    (hy : Y < ⊤) (hE : Y ≤ E * (I + ρ * X + ρ * Y))
    (hX : X ≤ S * (B + Y)) (hA : E * (1+S) ≤ A) (hs : 2 * (ρ*A) ≤ 1) :
    Y ≤ 2*A * (I + ρ * B) := by
  rw [mul_assoc]
  refine absorb_finite hy hs ?_
  have hi := mul_le_mul_right hX ρ
  have hh : I + ρ * (S*(B+Y)) + ρ*Y ≤ (1+S) * ((I + ρ*B) + ρ*Y) := by
    refine le_trans (b := (I + ρ * (S*(B+Y)) + ρ*Y) + (ρ*B + S*I)) le_self_add ?_
    exact le_of_eq (by ring)
  refine hE.trans ((mul_le_mul_right ((add_le_add (add_le_add le_rfl hi) le_rfl).trans hh) _).trans ?_)
  rw [← mul_assoc]
  exact (mul_le_mul_left hA _).trans_eq (by ring)

variable {ι : Type*}

theorem split_source (j : ℕ) (hj : 2 ≤ j) (D Y G : ℕ → ι → ℝ≥0∞) (i : ι) :
    (∑ a ∈ Finset.range (j-1), (D (j-1-a+1) i * G a i + D (j-1-a) i * Y (a+1) i)) =
      D j i * G 0 i + rest j D Y G i := by
  rw [Finset.sum_add_distrib,show j-1 = j-2+1 by omega,Finset.sum_range_succ']
  have he : (∑ a ∈ Finset.range (j-2), D (j-2+1-(a+1)+1) i * G (a+1) i) =
      ∑ a ∈ Finset.range (j-2), D (j-2+1-a) i * G (a+1) i := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [show j-2+1-(a+1)+1 = j-2+1-a by omega]
  rw [he,Nat.sub_zero,show j-2+1+1 = j by omega,rest,show j-1 = j-2+1 by omega]
  ac_rfl

theorem first_source (D Y G : ℕ → ι → ℝ≥0∞) (i : ι) {e : ℝ≥0∞} (he : e ≤ 1) :
    D 1 i * G 0 i + e * Y 1 i ≤ D 1 i * G 0 i + rest 1 D Y G i + Y 1 i := by
  simp only [rest,Nat.reduceSub,Finset.range_zero,Finset.sum_empty,add_zero]
  exact add_le_add le_rfl (mul_le_of_le_one_left zero_le he)

end Curvature.Registration.Prefix.Induction
