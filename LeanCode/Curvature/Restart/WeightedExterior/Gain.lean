import Curvature.Restart.WeightedExterior.Correction

/-!
# Recovering the weighted Hessian from the lapse trace

Use the elementary square inequality before integration. This
avoids dividing by a norm and covers its vanishing case.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def gain (Λ M : ℝ) :=
  2 * (Λ^2 * (42 * Λ^2)^2) + (Λ^2 * (81 * (2 * rateA Λ M)))^2

theorem gain_nonneg (Λ M : ℝ) : 0 ≤ gain Λ M := by unfold gain; positivity

theorem Young {x y a b : ℝ} :
    2 * (a * y ^ 2 + b * y * x) ≤ (2*a + b^2)*y^2 + x^2 := by
  nlinarith only [sq_nonneg (b*y-x)]

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Slice
variable (h : Slice R Λ M g k n)
include h

variable (hm : Multiplier R M m)
include hm

omit hm in
theorem elliptic_lower (hx : x ∈ exterior R) :
    target m n x ^ 2 ≤ Λ^2 * full g m n x := by
  have hh := matrix_lower h.metric hx (fun i j => N n i j x)
  rw [← ordered_N,inv_pow,inv_mul_le_iff₀ (by
    have := zero_lt_one.trans_le h.metric.lower
    positivity)] at hh
  rw [target,mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm]
  simp only [full,coeff,Fintype.sum_prod_type,Finset.mul_sum,sq,mul_assoc]

theorem Young_bound (hx : x ∈ exterior R) :
    2 * Λ^2 * (mainTerm g m n x + remTerm g m n x) ≤
      gain Λ M * source g k m n x ^ 2 + target m n x ^ 2 := by
  have hp := hm.nonneg x hx
  have hs := source_nonneg hm g k n hx
  have hm' : mainTerm g m n x ≤ (42 * Λ^2)^2 * source g k m n x ^ 2 := by
    change (m x * principal g n x)^2 ≤ _
    rw [← mul_pow]
    rw [← sq_abs,← sq_abs (42 * Λ^2 * source g k m n x)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul,abs_of_nonneg hp,abs_of_nonneg (by positivity : 0 ≤ 42 * Λ^2 * source g k m n x)]
    refine (mul_le_mul_of_nonneg_left (h.principal_bound hx) hp).trans ?_
    unfold source
    rw [mul_left_comm (m x),← mul_assoc (m x)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  have he : remTerm g m n x ≤ 81 * (2 * rateA Λ M * source g k m n x * target m n x) :=
    (le_abs_self _).trans (abs₄ _ (h.correction_bound hm hx))
  refine (mul_le_mul_of_nonneg_left (add_le_add hm' he) (by positivity : 0 ≤ 2*Λ^2)).trans ?_
  unfold gain
  refine le_trans (le_of_eq ?_)
    (Young (x := target m n x) (y := source g k m n x)
      (a := Λ^2 * (42 * Λ^2)^2) (b := Λ^2 * (81 * (2 * rateA Λ M))))
  ring

end Slice
end Curvature.Restart.Exterior
