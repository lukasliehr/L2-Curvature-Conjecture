import Curvature.Regional.Estimate.Constants

/-!
# Uniform deformation constant

Lemma 120.15 (st:a20-low-transfer-masks:balance). The same constant
is used for all cuts, before choosing the phase or the cutoff time.
-/

open scoped Real
noncomputable section

namespace Curvature.Regional

def bulkConstant (C : ℝ) := 3/2 * C + 3 * √2 * trConstant C

theorem bulkConstant_nonneg {C : ℝ} (hc : 1 ≤ C) : 0 ≤ bulkConstant C := by
  have := trConstant_nonneg hc
  have := zero_lt_one.trans_le hc
  unfold bulkConstant
  positivity

end Curvature.Regional
