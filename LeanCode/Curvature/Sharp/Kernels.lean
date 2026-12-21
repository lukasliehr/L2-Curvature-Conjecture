import Curvature.Sharp.Kernels.Divergence
import Curvature.Sharp.Kernels.Embedding
import Curvature.Sharp.Kernels.RealInput

/-!
# Plane bands and one inverse derivative

Lemma `sc:sharp:kernels`. The two gradient multipliers and the
inverse derivative act on all of L² by zero extension of their
symbols. The derivative identities on each band are pointwise.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem kernels_inverse {u : L2Class 2 ℂ} (h : Localized N j u) (hj : 0 < j) :
    let V := inverseDeriv N j u
    Localized N j V ∧ ‖V‖ ≤ kernelConstant N * ‖u‖ ∧
      ∀ x : X, rep u x = (scale j)⁻¹ • (∑ i, fderiv ℝ (rep V) x (axis i) i) := by
  intro V
  refine ⟨localized_inverseDeriv N j u,
    (inverseDeriv N j).le_of_opNorm_le (norm_inverseDeriv N j) u,fun x => ?_⟩
  dsimp only [V]
  rw [h.divergence hj x,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (scale_pos j).ne'

theorem Localized.kernels [InnerProductSpace ℂ E] [CompleteSpace E]
    {u : L2Class 2 E} (h : Localized N j u) :
    ContDiff ℝ ∞ (rep u) ∧ rep u =ᵐ[volume] u ∧
    eLpNorm u ⊤ volume ≤ ENNReal.ofReal (kernelConstant N * scale j * ‖u‖) ∧
    classicalGradient (rep u) =ᵐ[volume] bandGradient N j E u ∧
    ‖bandGradient N j E u‖ ≤ kernelConstant N * scale j * ‖u‖ :=
  ⟨h.rep_smooth,h.rep_ae,h.infty,h.gradient_ae,
    (bandGradient N j E).le_of_opNorm_le (norm_bandGradient N j E) u⟩

theorem RealLocalized.kernels [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : L2Class 2 E} (h : RealLocalized N j u) :
    ContDiff ℝ ∞ (realRep u) ∧ realRep u =ᵐ[volume] u ∧
    eLpNorm u ⊤ volume ≤ ENNReal.ofReal (kernelConstant N * scale j * ‖u‖) ∧
    classicalGradient (realRep u) =ᵐ[volume] realBandGradient N j E u ∧
    ‖realBandGradient N j E u‖ ≤ kernelConstant N * scale j * ‖u‖ :=
  ⟨h.rep_smooth,h.rep_ae,h.infty,h.gradient_ae,
    (realBandGradient N j E).le_of_opNorm_le (norm_realBandGradient N j E) u⟩

end Curvature.Sharp
