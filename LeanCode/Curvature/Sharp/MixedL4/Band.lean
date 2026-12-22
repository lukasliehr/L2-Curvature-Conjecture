import Curvature.Sharp.Kernels
import Curvature.Sharp.SquareSum
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Bernstein control by the derivative on positive blocks

On the annulus the gradient symbol has length at least π times
the dyadic scale. The full gradient and the sum of the two partial
norms both control the corresponding block supremum.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Sharp.MixedL4
open Sobolev (L2Class Gradient classicalGradient axis embedL2 Complexified)

variable {j : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem grad_sum {g : X → Gradient 2 E} (hg : MemLp g 2 volume) :
    eLpNorm g 2 volume ≤ ∑ i, eLpNorm (fun x => g x i) 2 volume := by
  have he := Sobolev.eLpNorm_gradient_sq hg
  rw [Fin.sum_univ_two] at he ⊢
  have hm (i : Fin 2) := (hg.eval_piLp i).2.ne
  rw [← ENNReal.toReal_le_toReal hg.2.ne (ENNReal.add_ne_top.mpr ⟨hm _,hm _⟩),
    ENNReal.toReal_add (hm _) (hm _)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,add_sq]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E] {v : L2Class 2 E}

theorem band_lower (hv : Localized 1 j v) (hj : 0 < j) :
    π * scale j * ‖v‖ ≤ ‖bandGradient 1 j E v‖ := by
  rw [← Lp.norm_fourier_eq v,← Lp.norm_fourier_eq (bandGradient 1 j E v)]
  have hs := scale_pos j
  rw [← Real.norm_of_nonneg (mul_pos Real.pi_pos hs).le,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_smul (π * scale j) (𝓕 v : L2Class 2 E),
    (Kernels.gradientSymbol 1 j).frequency v,hv] with ξ he hg hξ
  rw [he,Pi.smul_apply]
  by_cases hm : ξ ∈ band 1 j
  · have hb : π * scale j ≤ 2 * π * ‖ξ‖ := by
      have hh := hm.2.resolve_left hj.ne'
      rw [show scale 1 = 2 by simp [scale]] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
    change _ ≤ ‖(𝓕 ((Kernels.gradientSymbol 1 j).operator v) : L2Class 2 (Gradient 2 E)) ξ‖
    rw [hg,norm_smul,Real.norm_of_nonneg (mul_pos Real.pi_pos hs).le]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Sobolev.gradient_norm_sq]
    simp only [Kernels.VectorSymbol.product,Kernels.gradientSymbol,PiLp.toLp_apply,
      indicator_of_mem hm,norm_smul,mul_pow,← Finset.sum_mul,derSymbol_sq]
    have hsq := pow_le_pow_left₀ (mul_pos Real.pi_pos hs).le hb 2
    simp only [mul_pow] at hsq
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · rw [hξ hm,smul_zero,norm_zero]
    exact norm_nonneg _

theorem band_sup (hv : Localized 1 j v) (hj : 0 < j) :
    eLpNorm v ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) * ‖bandGradient 1 j E v‖ₑ := by
  have hu : scale j * ‖v‖ ≤ ‖bandGradient 1 j E v‖ := by
    refine le_trans ?_ (band_lower hv hj)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (scale_pos j).le
      (by linarith [Real.pi_gt_three] : 1 ≤ π)) (norm_nonneg _)
  refine hv.infty.trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul (kernelConstant_pos 1).le,← ofReal_norm]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hu) _

theorem band_partials (hv : Localized 1 j v) (hj : 0 < j) :
    eLpNorm v ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) *
      ∑ i, eLpNorm (fun x => fderiv ℝ (rep v) x (axis i)) 2 volume := by
  refine (band_sup hv hj).trans ?_
  rw [Lp.enorm_def,← eLpNorm_congr_ae hv.gradient_ae]
  exact mul_le_mul_right (grad_sum ((Lp.memLp _).ae_eq hv.gradient_ae.symm)) _

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {v : L2Class 2 E}

theorem real_band_sup (hv : RealLocalized 1 j v) (hj : 0 < j) :
    eLpNorm v ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) * ‖realBandGradient 1 j E v‖ₑ := by
  have he : eLpNorm v ⊤ volume = eLpNorm (embedL2 v) ⊤ volume := by
    rw [eLpNorm_congr_ae (Sobolev.embedL2_ae v)]
    exact eLpNorm_congr_norm_ae (.of_forall fun x => (Complexified.embed.norm_map (v x)).symm)
  rw [he,← ofReal_norm,← Sobolev.norm_embedGradientL2,hv.embed_gradient_class,ofReal_norm]
  exact band_sup hv hj

theorem real_band_partials (hv : RealLocalized 1 j v) (hj : 0 < j) :
    eLpNorm v ⊤ volume ≤ ENNReal.ofReal (kernelConstant 1) *
      ∑ i, eLpNorm (fun x => fderiv ℝ (realRep v) x (axis i)) 2 volume := by
  refine (real_band_sup hv hj).trans ?_
  rw [Lp.enorm_def,← eLpNorm_congr_ae hv.gradient_ae]
  exact mul_le_mul_right (grad_sum ((Lp.memLp _).ae_eq hv.gradient_ae.symm)) _

end Real
end Curvature.Sharp.MixedL4
