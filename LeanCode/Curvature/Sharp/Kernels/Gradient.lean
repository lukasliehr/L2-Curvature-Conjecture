import Curvature.Sharp.Kernels.Vector

/-!
# The gradient as a single bounded planar multiplier

The symbol is zero outside the whole prescribed band, even
for nonlocalized inputs. On a localized input its integral
inverse is the gradient of the smooth representative everywhere.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem derSymbol_norm (i : Fin 2) (ξ : X) :
    ‖derSymbol i ξ‖ = 2*π*|ξ i| := by
  simp [derSymbol,Real.norm_eq_abs,Real.pi_pos.le]

theorem derSymbol_sq (ξ : X) : ∑ i, ‖derSymbol i ξ‖^2 = (2*π*‖ξ‖)^2 := by
  simp only [derSymbol_norm,mul_pow,sq_abs,← Finset.mul_sum,EuclideanSpace.real_norm_sq_eq]

namespace Kernels

def gradientSymbol (N j : ℕ) : VectorSymbol N j (kernelConstant N * scale j) where
  value ξ i := (band N j).indicator (derSymbol i) ξ
  measurable i := (show Continuous (derSymbol i) by unfold derSymbol; fun_prop).measurable.indicator
    (band_closed N j).measurableSet
  outside _ h i := indicator_of_notMem h _
  nonnegative := (mul_pos (kernelConstant_pos N) (scale_pos j)).le
  bound := by
    intro ξ
    by_cases h : ξ ∈ band N j
    · simp only [indicator_of_mem h,derSymbol_sq]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ 2*π)).trans (gradient_constant N j)) _
    · simp only [indicator_of_notMem h,norm_zero,zero_pow (OfNat.ofNat_ne_zero _),
        Finset.sum_const_zero]
      exact sq_nonneg _

end Kernels

def bandGradient (N j : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : L2Class 2 E →L[ℂ] L2Class 2 (Gradient 2 E) :=
  (Kernels.gradientSymbol N j).operator

theorem norm_bandGradient (N j : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    ‖bandGradient N j E‖ ≤ kernelConstant N * scale j :=
  (Kernels.gradientSymbol N j).norm_operator

variable [InnerProductSpace ℂ E] [CompleteSpace E] {u : L2Class 2 E}

theorem localized_bandGradient (N j : ℕ) (u : L2Class 2 E) :
    Localized N j (bandGradient N j E u) := (Kernels.gradientSymbol N j).localized u

namespace Localized

variable (h : Localized N j u)
include h

theorem gradient_point (x : X) : classicalGradient (rep u) x = rep (bandGradient N j E u) x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (rep u) x (axis i) = rep ((Kernels.gradientSymbol N j).operator u) x i
  rw [h.rep_derivative,(Kernels.gradientSymbol N j).integral]
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ hξ
  by_cases hm : ξ ∈ band N j
  · rw [show (Kernels.gradientSymbol N j).value ξ i = derSymbol i ξ from indicator_of_mem hm _]
  · simp [hξ hm]

theorem gradient_ae :
    classicalGradient (rep u) =ᵐ[volume] bandGradient N j E u :=
  (EventuallyEq.of_eq (funext h.gradient_point)).trans (localized_bandGradient N j u).rep_ae

theorem gradient_bound :
    eLpNorm (classicalGradient (rep u)) 2 volume ≤
      ENNReal.ofReal (kernelConstant N * scale j * ‖u‖) := by
  rw [eLpNorm_congr_ae h.gradient_ae,← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((bandGradient N j E).le_of_opNorm_le (norm_bandGradient N j E) u)

end Localized
end Curvature.Sharp
