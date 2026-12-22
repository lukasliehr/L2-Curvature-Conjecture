import Curvature.Exterior.Coefficients.Cartesian.Scale
import Curvature.Exterior.Interior.Basic

/-!
# From centre estimates to the scaled norm on an annulus

In `st:a16-exterior:coefficients`, evaluate each multi-index at the
origin of the chart centred at the physical point. The conversion
costs a factor 16 per derivative. The second form has one additional
factor 16 because its local norm is multiplied by the chart scale.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Coefficients.Cartesian

open Einstein (SpatialVector)
open Weighted (JetIndex degree)
open Extension.Classical (classicalPartial)
open Initial.Annulus (cNorm)
open Interior (O)

def C (m : ℕ) := (Fintype.card (JetIndex m):ℝ) * 16^m

theorem one_le (m : ℕ) : 1 ≤ C m := by
  have hc : 0 < Fintype.card (JetIndex m) := Fintype.card_pos_iff.mpr ⟨Weighted.zeroIndex m⟩
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hc) (one_le_pow₀ (by norm_num))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : SpatialVector → E} {U : Set SpatialVector} {m : ℕ} {R b : ℝ}

theorem centre (hu : ContDiff ℝ ∞ u) (hR : 0 < R) (c : SpatialVector) (α : JetIndex m) :
    ENNReal.ofReal (R ^ degree α.val) * ‖classicalPartial α.val u c‖ₑ ≤
      ENNReal.ofReal (16^m) * cNorm (O (1/16)) m (fun y => u (c + lengthScale R • y)) := by
  let v := fun y => u (c + lengthScale R • y)
  have hc : ‖classicalPartial α.val v 0‖ₑ ≤ cNorm (O (1/16)) m v := by
    have hz : (0 : SpatialVector) ∈ O (1/16) := mem_ball_self (by norm_num)
    exact (le_iSup₂_of_le 0 hz le_rfl).trans
      ((Finset.single_le_sum (f := fun β : JetIndex m => ⨆ z ∈ O (1/16),
        ‖classicalPartial β.val v z‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ α)))
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (Weighted.mem_indices.mp α.property)
  refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.ofReal_le_ofReal hp) hc)
  unfold v
  rw [at_centre hu hR, enorm_smul, Real.enorm_of_nonneg (pow_nonneg (scale_pos hR).le _),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
    show 16 * lengthScale R = R by unfold lengthScale; ring]

theorem weighted (hu : ContDiff ℝ ∞ u) (hR : 0 < R) {a : ℝ≥0∞}
    (h : ∀ c ∈ U, a * cNorm (O (1/16)) m (fun y => u (c + lengthScale R • y)) ≤ ENNReal.ofReal b) :
    a * scaledNorm R U m u ≤ ENNReal.ofReal (C m * b) := by
  rw [scaledNorm, Finset.mul_sum, C, mul_assoc (Fintype.card (JetIndex m) : ℝ),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun α _ => ?_
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun c hc => (mul_le_mul_right (centre hu hR c α) a).trans ?_
  rw [mul_left_comm, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (h c hc) _

/-- This works for any comparison set, including the closed buffer
`buffer R 3` and both of its boundary spheres. -/
theorem of_local (hu : ContDiff ℝ ∞ u) (hR : 0 < R) (_hb : 0 ≤ b)
    (h : ∀ c ∈ U, cNorm (O (1/16)) m (fun y => u (c + lengthScale R • y)) ≤ ENNReal.ofReal b) :
    scaledNorm R U m u ≤ ENNReal.ofReal (C m * b) := by
  simpa only [one_mul] using weighted (U := U) (m := m) (b := b) hu hR (a := 1)
    (fun c hc => by rw [one_mul]; exact h c hc)

theorem second (hu : ContDiff ℝ ∞ u) (hR : 0 < R) (_hb : 0 ≤ b)
    (h : ∀ c ∈ U, ENNReal.ofReal (lengthScale R) *
      cNorm (O (1/16)) m (fun y => u (c + lengthScale R • y)) ≤ ENNReal.ofReal b) :
    ENNReal.ofReal R * scaledNorm R U m u ≤ ENNReal.ofReal (16 * C m * b) := by
  have he : ENNReal.ofReal R = ENNReal.ofReal 16 * ENNReal.ofReal (lengthScale R) := by
    rw [← ENNReal.ofReal_mul (by norm_num), show 16 * lengthScale R = R by unfold lengthScale; ring]
  rw [he,mul_assoc,mul_assoc (16:ℝ),ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_right (weighted hu hR h) _

end Curvature.Exterior.Coefficients.Cartesian
