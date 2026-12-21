import Curvature.Parabolic.Continuation.Sixth.Factor
import Curvature.Parabolic.Continuation.Sixth.Pairing
import Curvature.Parabolic.Continuation.Sixth.Weighted
import Curvature.Parabolic.Continuation.Sixth.Laplace

/-!
# Absorbing the leading derivative in the graph equation

In `sc:paracont:continuation` the zeroth order terms depend only on
upper bounds D and M for the data radius and sixth-order size.
The coefficient of the highest derivative is numerical.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Continuation.Sixth
open Sobolev (directional axis)
open Graph (Plane)
open Threshold (Lstar ε)
open ForcingFive (constant)

def C (D M : ℝ) := (3:ℝ)^((5:ℝ)/2) * constant D M
def B (D M : ℝ) := 4 * (1 + C D M)^2
def C₆ (L D M : ℝ) := 2 * (3:ℝ)^6 * Real.exp (B D M * L)

theorem B_nonneg (D M : ℝ) : 0 ≤ B D M := by unfold B; positivity
theorem C₆_pos (L D M : ℝ) : 0 < C₆ L D M := by unfold C₆; positivity

theorem absorb {f : Plane → ℝ} {D M : ℝ} {v : H 6} {z : H 7}
    (hf : ContDiff ℝ ∞ f) (hu : Represents 5 f (down v - lap z))
    (hh : ∀ l : List (Fin 2), l.length ≤ 5 →
      (eLpNorm (directional (l.map axis) f) 2 volume).toReal ≤
        Lstar * ε * ‖z‖ + constant D M * (1+‖mid z‖)) :
    ‖down v - lap z‖ ≤ ‖z‖/4 + C D M * (1+‖mid z‖) := by
  refine (weighted (ENNReal.toReal_nonneg.trans (hh [] (by decide))) hf hu hh).trans ?_
  rw [mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
  refine add_le_add ?_ le_rfl
  exact (mul_le_mul_of_nonneg_right Threshold.leading (norm_nonneg z)).trans_eq (by ring)

theorem energy_bound {D M : ℝ} {v : H 6} {z : H 7}
    (h : ‖down v - lap z‖ ≤ ‖z‖/4 + C D M * (1 + ‖mid z‖)) :
    2 * ⟪mid z,v⟫ + ‖z‖^2 ≤ B D M * (1 + ‖mid z‖^2) := by
  refine differential model (fun y => realLower_norm _ y) z v (c := C D M) ?_
  rw [neg_apply,← sub_eq_add_neg]
  exact h

theorem growth {a b D M : ℝ} (hab : a ≤ b) {u : ℝ → H 6}
    (hu : ContinuousOn u (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt u v t ∧
      2 * ⟪u t,v⟫ ≤ B D M * (1 + ‖u t‖^2)) :
    1 + ‖u b‖^2 ≤ Real.exp (B D M*(b-a)) * (1 + ‖u a‖^2) :=
  factor hab hu h

theorem uniform_bound {a b L D M x y : ℝ} (hl : b-a ≤ L)
    (h : 1 + x^2 ≤ Real.exp (B D M*(b-a)) * (1 + y^2)) :
    x^2 ≤ C₆ L D M * (1 + y^2) := by
  refine (le_add_of_nonneg_left zero_le_one).trans (h.trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (B_nonneg D M))).trans ?_
  exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)

end Curvature.Parabolic.Continuation.Sixth
