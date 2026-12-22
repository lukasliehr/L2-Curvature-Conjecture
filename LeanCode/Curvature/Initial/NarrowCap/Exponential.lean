import Curvature.Initial.NarrowCap.Jet

/-!
# The phase exponential and its difference from one

For `st:initial-coercivity:narrow-cap`, each differentiated term
retains a single small factor. The other exponential derivatives
use the uniform upper bound, so the estimate also handles zero
phase error.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.NarrowCap
open Rectangular (Point box region Partial Controlled)

def expCost (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => expCost A n + 2^n * (expCost A n * (1+A))

theorem expCost_pos {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : 0 < expCost A n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [expCost]; positivity

namespace Good

variable {l L R A B : ℝ} {s : List (Fin 3)} {f : Point → ℂ}

theorem cexp (hf : Good l L R s A f) (hA : 0 ≤ A)
    (hu : ∀ u ∈ box l L R, ‖Complex.exp (f u)‖ ≤ 1) :
    Good l L R s (expCost A s.length) (fun u => Complex.exp (f u)) := by
  induction s with
  | nil =>
    rw [Good] at hf
    exact ⟨Complex.continuous_exp.comp_continuousOn hf.continuous,hu⟩
  | cons i s ih =>
    rw [Good] at hf ⊢
    obtain ⟨ha,r,hr,hb⟩ := hf
    have hc := expCost_pos hA s.length
    have he := ih ha
    rw [List.length_cons,expCost]
    refine ⟨he.mono (le_add_of_nonneg_right (by positivity)),
      (fun u => Complex.exp (f u) * r u),?_,
      (he.mul hc.le hA hb).mono (le_trans ?_ (le_add_of_nonneg_left hc.le))⟩
    · intro u h
      simpa only [zero_smul,add_zero] using! (hr u h).cexp
    gcongr
    exact le_add_of_nonneg_left zero_le_one

theorem difference (hf : Good l L R s A f) (hA : 0 ≤ A) (hB : A ≤ B)
    (hu : ∀ u ∈ box l L R, ‖Complex.exp (f u)‖ ≤ 1)
    (hv : ∀ u ∈ box l L R, ‖Complex.exp (f u) - 1‖ ≤ A) :
    Good l L R s (expCost B s.length * A) (fun u => Complex.exp (f u) - 1) := by
  have hc := hA.trans hB
  induction s with
  | nil =>
    rw [Good,List.length_nil,expCost,one_mul]
    rw [Good] at hf
    exact ⟨(Complex.continuous_exp.comp_continuousOn hf.continuous).sub continuousOn_const,hv⟩
  | cons i s ih =>
    rw [Good] at hf ⊢
    obtain ⟨ha,r,hr,hb⟩ := hf
    have hp := expCost_pos hc s.length
    have he := (ha.mono hB).cexp hc hu
    rw [List.length_cons,expCost,add_mul]
    refine ⟨(ih ha).mono (le_add_of_nonneg_right (by positivity)),
      (fun u => Complex.exp (f u) * r u),?_,
      (he.mul hp.le hA hb).mono (le_trans ?_ (le_add_of_nonneg_left (by positivity)))⟩
    · intro u h
      simpa only [zero_smul,add_zero] using! (hr u h).cexp.sub_const 1
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right hc)) (by positivity)) hA

end Good
end Curvature.Initial.NarrowCap
