import Curvature.Exterior.Phase.Scaling

/-!
# Physical powers of the radius in the affine phase bounds

Step 3 of `st:a16-exterior:phase`. The two value estimates use a common
constant at the requested order. The order-four wave estimate and
the two orders of the normal difference use the extra constant at six.
-/

noncomputable section

namespace Curvature.Exterior.Phase

def mainCost (m : ℕ) (P : ℝ) := 2 * (roundCost m * P)

def extraCost (P : ℝ) := max (roundCost 4 * P) (2 * (roundCost 1 * P))

variable {R ε E P C x y : ℝ} {d m : ℕ}

theorem mainCost_pos (m : ℕ) (hP : 0 < P) : 0 < mainCost m P :=
  mul_pos two_pos (mul_pos (roundCost_pos m) hP)

theorem extraCost_pos (hP : 0 < P) : 0 < extraCost P :=
  (mul_pos (roundCost_pos 4) hP).trans_le (le_max_left ..)

theorem value_power (hR : 0 < R) (he : ε = R^(-(1/2:ℝ))*E) (B P : ℝ) (d : ℕ) :
    B * (P*ε) / R^d = (B*P) * R^(-(1/2:ℝ) - (d:ℝ)) * E := by
  rw [he, Real.rpow_sub hR, Real.rpow_natCast]
  ring

theorem derivative_power (hR : 0 < R) (he : ε = R^(-(1/2:ℝ))*E) (B P : ℝ) (d : ℕ) :
    B * (P*ε/R) / R^d = (B*P) * R^(-(3/2:ℝ) - (d:ℝ)) * E := by
  rw [he, Real.rpow_sub hR, Real.rpow_natCast, show -(3/2:ℝ) = -(1/2) + -1 by norm_num,
    Real.rpow_add hR, Real.rpow_neg_one]
  ring

private theorem increase {A r : ℝ} (hR : 0 < R) (hE : 0 ≤ E) (hc : A ≤ C) :
    A * R^r * E ≤ C * R^r * E :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hR.le _)) hE

private theorem combine {A r : ℝ} (hR : 0 < R) (hE : 0 ≤ E) (hc : 2*A ≤ C)
    (hx : x ≤ A * R^r * E) (hy : y ≤ A * R^r * E) :
    x + y ≤ C * R^r * E := by
  refine (add_le_add hx hy).trans (le_trans ?_ (increase (r := r) hR hE hc))
  exact le_of_eq (by ring)

theorem pair_bound (hR : 0 < R) (he : ε = R^(-(1/2:ℝ))*E)
    (hE : 0 ≤ E) (hc : mainCost m P ≤ C)
    (hx : x ≤ roundCost m * (P*ε) / R^d) (hy : y ≤ roundCost m * (P*ε) / R^d) :
    x + y ≤ C * R^(-(1/2:ℝ) - (d:ℝ)) * E := by
  rw [value_power hR he] at hx hy
  exact combine hR hE hc hx hy

theorem momentum_bound (hR : 0 < R) (he : ε = R^(-(1/2:ℝ))*E)
    (hE : 0 ≤ E) (hP : 0 ≤ P) (hc : mainCost m P ≤ C)
    (hx : x ≤ roundCost m * (P*ε/R) / R^d) :
    x ≤ C * R^(-(3/2:ℝ) - (d:ℝ)) * E := by
  rw [derivative_power hR he] at hx
  have hl := le_mul_of_one_le_left (mul_nonneg (roundCost_pos m).le hP) (one_le_two (α := ℝ))
  exact hx.trans (increase hR hE (hl.trans hc))

theorem wave_bound (hR : 0 < R) (he : ε = R^(-(1/2:ℝ))*E)
    (hE : 0 ≤ E) (hc : extraCost P ≤ C) (hx : x ≤ roundCost 4 * (P*ε/R) / R^d) :
    x ≤ C * R^(-(3/2:ℝ) - (d:ℝ)) * E := by
  rw [derivative_power hR he] at hx
  exact hx.trans (increase hR hE ((le_max_left ..).trans hc))

/-- The value and the first round derivative have spatial order zero. -/
theorem contrast_bound (hR : 0 < R) (he : ε = R^(-(1/2:ℝ))*E)
    (hE : 0 ≤ E) (hc : extraCost P ≤ C)
    (hx : x ≤ roundCost 1 * (P*ε/R)) (hy : y ≤ roundCost 1 * (P*ε/R)) :
    x + y ≤ C * R^(-(3/2:ℝ)) * E := by
  have eq : roundCost 1 * (P*ε/R) = (roundCost 1 * P) * R^(-(3/2:ℝ)) * E := by
    simpa using derivative_power hR he (roundCost 1) P 0
  exact combine hR hE ((le_max_right ..).trans hc) (hx.trans_eq eq) (hy.trans_eq eq)

end Curvature.Exterior.Phase
