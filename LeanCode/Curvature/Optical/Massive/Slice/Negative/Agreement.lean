import Curvature.Optical.Massive.Slice.Negative.Basic
import Curvature.Sharp.SquareSum

/-!
# Compatibility of both Fourier realizations

The chart distributions of the shift and of the covariant
gradient do not change under lowering the Sobolev order.
In particular the negative-order inverse restricts to the pivot
inverse. This proves the negative estimate of `st:a16-massive:slice`
without smallness beyond that used to construct the models.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X hSize)
open Sobolev (L2Class Hs Gradient)
open Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem lower_distribution {a b : ℝ} (hab : a ≤ b) (u : Hs b 2 W) :
    complexInjection a (Hs.lower hab u) = complexInjection b u := by
  refine Subtype.ext (funext fun φ => ?_)
  rw [complexInjection_apply,complexInjection_apply,Hs.action_lower]

theorem lower_size {a : ℝ} (ha : a ≤ 0) (u : L2Class 2 W) :
    ‖Hs.lower ha ((Hs.zeroEquiv 2 W).symm u)‖ₑ = hSize a (𝓕 u : L2Class 2 W) := by
  rw [← Sharp.hSize_frequency,Sharp.hSize_congr a (Hs.frequency_lower ha _),Sharp.hSize_physical]

variable [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

theorem lower_physical {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : Hs b 2 W) :
    physical ha (Hs.lower hab u) = physical (ha.trans hab) u := by
  apply L1Loc.injection_injective
  rw [physical_as,physical_as,lower_distribution]

namespace Models

variable [FiniteDimensional ℂ W] {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η}
    (M : Models D P C)

local notation "lo" => (show (-(1/2):ℝ) ≤ 0 by norm_num)
local notation "hi" => (show (1/2:ℝ) ≤ 1 by norm_num)

theorem shift_agreement (u : Hs 1 2 W) :
    M.halfPlus.e (Hs.lower hi u) = Hs.lower lo (M.plus.e u) := by
  apply complexInjection_injective
  rw [M.halfPlus.equation,lower_distribution lo,M.plus.equation,lower_physical,
    lower_distribution]

theorem inverse_agreement (u : Hs 0 2 W) :
    M.halfPlus.e.symm (Hs.lower lo u) = Hs.lower hi (M.plus.e.symm u) := by
  apply M.halfPlus.e.injective
  rw [ContinuousLinearEquiv.apply_symm_apply,M.shift_agreement,
    ContinuousLinearEquiv.apply_symm_apply]

theorem gradient_agreement (u : Hs 1 2 W) :
    M.halfGradient.out (Hs.lower hi u) = Hs.lower lo (M.gradient.out u) := by
  apply complexInjection_injective
  rw [lower_distribution]
  refine Subtype.ext (funext fun φ => PiLp.ext fun i => ?_)
  rw [M.halfGradient.out_test,M.gradient.out_test,lower_physical]

theorem R₀_agreement (v : L2Class 2 W) :
    M.Rhalf (Hs.lower lo ((Hs.zeroEquiv 2 W).symm v)) =
      Hs.lower lo ((Hs.zeroEquiv 2 (Gradient 2 W)).symm (M.R₀ v)) := by
  rw [Rhalf_apply,M.inverse_agreement,M.gradient_agreement,R₀_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem R₀_negative (v : L2Class 2 W) :
    hSize (-(1/2)) (𝓕 (M.R₀ v) : L2Class 2 (Gradient 2 W)) ≤
      ENNReal.ofReal (4*C) * hSize (-(1/2)) (𝓕 v : L2Class 2 W) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ W = r := NormedSpace.restrictScalars_eq ℝ ℂ
  subst r
  have hc : 0 ≤ C := (norm_nonneg _).trans (M.halfGradient.bound 0)
  rw [← lower_size lo,← lower_size lo,← M.R₀_agreement,
    ← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (M.Rhalf_bound _)

end Models
end Curvature.Optical.Massive.Graph
