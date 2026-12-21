import Curvature.Restart.WeightedData.Comparison.Slots

/-!
# Comparing the weighted energy with its Euclidean square sum

Step 1 of `st:fd204-2:weighted-data`. The two- and three-slot
comparisons apply independently to the ordered arrays K and H.
The scalar multiplier is arbitrary and the lower-order block uses
the unchanged Euclidean length.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Kronecker
noncomputable section

namespace Curvature.Restart.Exterior

variable {R Λ : ℝ} {g : X → Mat} {x : X}

private theorem combine {k h a b m u : ℝ} (hc : 1 ≤ Λ)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hu : 0 ≤ u)
    (ha : Λ⁻¹ ^ 2 * k ≤ a ∧ a ≤ Λ ^ 2 * k)
    (hb : Λ⁻¹ ^ 3 * h ≤ b ∧ b ≤ Λ ^ 3 * h) :
    Λ⁻¹ ^ 3 * (m * (k+h) + u) ≤ m * (a+b) + u ∧
      m * (a+b) + u ≤ Λ ^ 3 * (m * (k+h) + u) := by
  have hp := zero_lt_one.trans_le hc
  have hi := inv_le_one_of_one_le₀ hc
  have hl : Λ⁻¹ ^ 3 ≤ Λ⁻¹ ^ 2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hi
  have ht := pow_le_pow_right₀ hc (by decide : 2 ≤ 3)
  have he := pow_le_one₀ (inv_nonneg.mpr hp.le) hi (n := 3)
  have hn := one_le_pow₀ (n := 3) hc
  constructor
  · rw [mul_add,mul_left_comm,mul_add (Λ⁻¹ ^ 3)]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      ((mul_le_mul_of_nonneg_right hl hk).trans ha.1) hb.1) hm) (mul_le_of_le_one_left hu he)
  · rw [mul_add (Λ ^ 3),mul_left_comm (Λ ^ 3),mul_add (Λ ^ 3)]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (ha.2.trans (mul_le_mul_of_nonneg_right ht hk)) hb.2) hm) (le_mul_of_one_le_left hu hn)

theorem energy_density_bounds (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (k : X → Mat) (m : X → ℝ) (hx : x ∈ exterior R) :
    Λ⁻¹ ^ 3 * (ζ m x ^ 2 * Wsq g k x) ≤ density g k m x ∧
      density g k m x ≤ Λ ^ 3 * (ζ m x ^ 2 * Wsq g k x) := by
  rw [weighted_split,density]
  exact combine hg.lower (sq_nonneg _) (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (Usq_nonneg g k x))
    (pairK_bounds hg hx (Karray k x)) (pairH_bounds hg hx (Harray g x))

theorem density_nonneg (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (k : X → Mat) (m : X → ℝ) (hx : x ∈ exterior R) :
    0 ≤ density g k m x :=
  (mul_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hg.lower)) _)
    (mul_nonneg (sq_nonneg _) (Wsq_nonneg g k x))).trans (energy_density_bounds hg k m hx).1

end Curvature.Restart.Exterior
