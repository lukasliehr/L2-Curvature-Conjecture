import Curvature.Sharp.SquareSum.Blocks

/-!
# Physical L² forms of the dyadic norm estimates

Use the order-zero inverse isometry. The comparison order is
arbitrary, and the weighted Fourier length is allowed to be infinite.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

variable (C : Cutoff) (s : ℝ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem hSize_physical (u : L2Class 2 E) :
    hSize s ((Hs.zeroEquiv 2 E).symm u).frequency = hSize s (𝓕 u : L2Class 2 E) := by
  have he := Hs.fourier_physical le_rfl ((Hs.zeroEquiv 2 E).symm u)
  rw [Hs.physical_zero,LinearIsometryEquiv.apply_symm_apply] at he
  exact hSize_congr s he.symm

theorem project_square_sum (u : L2Class 2 E) :
    ENNReal.ofReal (1/2 * (14:ℝ) ^ (-2*|s|)) * hSize s (𝓕 u : L2Class 2 E) ^ 2 ≤
      ∑' j, ENNReal.ofReal (scale j ^ (2*s)) * ‖project C j u‖ₑ ^ 2 ∧
    (∑' j, ENNReal.ofReal (scale j ^ (2*s)) * ‖project C j u‖ₑ ^ 2) ≤
      ENNReal.ofReal ((14:ℝ) ^ (2*|s|)) * hSize s (𝓕 u : L2Class 2 E) ^ 2 := by
  rw [← hSize_physical]
  exact square_sum C s ((Hs.zeroEquiv 2 E).symm u)

theorem project_estimate (j : ℕ) (u : L2Class 2 E) :
    ENNReal.ofReal (scale j ^ s) * ‖project C j u‖ₑ ≤
      ENNReal.ofReal ((14:ℝ)^|s|) * hSize s (𝓕 u : L2Class 2 E) := by
  rw [← hSize_physical]
  exact block_estimate C s j ((Hs.zeroEquiv 2 E).symm u)

theorem widen_estimate (N j : ℕ) (u : L2Class 2 E) :
    ENNReal.ofReal (scale j ^ s) * ‖widen C N j u‖ₑ ≤
      ENNReal.ofReal ((2:ℝ)^(((N:ℝ)+4)*|s|)) * hSize s (𝓕 u : L2Class 2 E) := by
  rw [← hSize_physical]
  exact enlarged_estimate C s N j ((Hs.zeroEquiv 2 E).symm u)

end Curvature.Sharp
