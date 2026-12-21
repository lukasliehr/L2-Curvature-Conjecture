import Curvature.Einstein.EuclideanNorms.Low
import Curvature.Einstein.EuclideanNorms.Embedding

/-!
# Euclidean Sobolev and ordered derivative bounds

Lemma 27.28 (`st:fd029-1:euclidean-norms`). The constants are independent
of the target space. The stronger order-j estimate uses √(j!) and a
single bound suffices for all low-order terms. The unique continuous
representative and the supremum distance estimate are given by
`Weighted.MemSobolev.bounded_representative` and `.bounded_distance`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein
open Weighted (X ordered MemSobolev unweightedNorm euclideanConstant)

def euclideanBound : ℝ≥0∞ := 3 * euclideanConstant

theorem euclideanBound_finite : euclideanBound < ⊤ :=
  ENNReal.mul_lt_top (by norm_num) Weighted.euclideanConstant_finite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X → E}

theorem euclidean_norms :
    (MemSobolev ⊤ 1 f → eLpNorm f 6 volume + eLpNorm f 3 volume ≤
      euclideanBound * unweightedNorm ⊤ 1 f) ∧
    (MemSobolev ⊤ 2 f → eLpNorm f ∞ volume + eLpNorm (ordered ⊤ 1 f) 6 volume +
      eLpNorm (ordered ⊤ 1 f) 3 volume ≤ euclideanBound * unweightedNorm ⊤ 2 f) ∧
    (∀ m : ℕ, MemSobolev ⊤ m f → ∀ j ≤ m,
      eLpNorm (ordered ⊤ j f) 2 volume ≤
        ENNReal.ofReal (Real.sqrt m.factorial) * unweightedNorm ⊤ m f) := by
  refine ⟨fun hf => ?_,fun hf => ?_,fun m hf j hj => ?_⟩
  · obtain ⟨ha,hb⟩ := hf.six_three
    refine (add_le_add ha hb).trans ?_
    rw [euclideanBound,mul_assoc,← two_mul]
    exact mul_le_mul_left (by norm_num) _
  · obtain ⟨ha,hb⟩ := hf.first_six_three
    refine (add_le_add (add_le_add hf.sup_bound ha) hb).trans_eq ?_
    rw [euclideanBound,mul_assoc,show (3:ℝ≥0∞) = 2+1 by norm_num,add_mul,one_mul,two_mul]
  · letI := FiniteDimensional.complete ℝ E
    rw [← Weighted.vol_top]
    exact (hf.1.ordered_bound hj).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.factorial_le hj)))) _)

end Curvature.Einstein
