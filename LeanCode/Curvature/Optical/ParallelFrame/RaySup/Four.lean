import Curvature.Optical.ParallelFrame.RaySup.Limit

/-!
# Fourth-norm bound for the maximal section length

The constant in `st:fm096-1:ray-sup` only involves the upper
spatial comparison. It is fixed before the interval, the fibre
rank, the bundle, the metric connection and the section.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X time slab xt)

def cost (A : ℝ) := (2:ℝ)^(1/4:ℝ) + √12 * A^(1/4:ℝ)

theorem cost_pos {A : ℝ} (hA : 1 ≤ A) : 0 < cost A := by
  unfold cost
  positivity

theorem estimate_le {A I S G : ℝ} (hA : 1 ≤ A) (hi : 0 ≤ I) :
    estimate I (√A*S) G ≤ cost A * (I + √G*√S) := by
  have hp := zero_le_one.trans hA
  have he : √(√A) = A ^ (1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp]
    norm_num
  rw [estimate,Real.sqrt_mul (Real.sqrt_nonneg A),he,cost]
  have hk : 0 ≤ (2:ℝ)^(1/4:ℝ) * (√G*√S) := by positivity
  have hl : 0 ≤ √12 * A^(1/4:ℝ) * I := by positivity
  linarith only [hk,hl]

variable {s A : ℝ} {f a g : Field}

theorem Control.four (d : Control s A f g a)
    (hi : eLpNorm (initial f) 4 volume < ⊤)
    (hf : eLpNorm f 2 (slab s) < ⊤)
    (hg : eLpNorm g 2 (slab s) < ⊤)
    (ha : eLpNorm a 2 (slab s) < ⊤) :
    xt s 4 ⊤ f ≤ ENNReal.ofReal (cost A) *
      (eLpNorm (initial f) 4 volume +
        eLpNorm g 2 (slab s)^(1/2:ℝ) * eLpNorm a 2 (slab s)^(1/2:ℝ)) := by
  have h := d.bounded ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hi.ne).ge (ENNReal.ofReal_toReal hg.ne).ge
    (ENNReal.ofReal_toReal ha.ne).ge (ENNReal.ofReal_toReal hf.ne).ge
  refine h.trans ((ENNReal.ofReal_le_ofReal (estimate_le d.compare
    ENNReal.toReal_nonneg)).trans_eq ?_)
  rw [ENNReal.ofReal_mul (cost_pos d.compare).le,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal hi.ne,ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← ENNReal.ofReal_rpow_of_nonneg
      ENNReal.toReal_nonneg (by norm_num),← ENNReal.ofReal_rpow_of_nonneg
      ENNReal.toReal_nonneg (by norm_num),ENNReal.ofReal_toReal hg.ne,ENNReal.ofReal_toReal ha.ne]

end Curvature.Optical.RaySup
