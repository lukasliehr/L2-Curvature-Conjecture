import Curvature.Sharp.Kernels.Basic

/-!
# The integral representative of a band-limited class

All differentiability orders come from the same integral inverse.
The first derivative formula keeps both the sign and the factor
of 2π in the scalar symbol.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]
variable [InnerProductSpace ℂ E] [CompleteSpace E] {u : L2Class 2 E}

def rep (u : L2Class 2 E) : X → E := 𝓕⁻ ((𝓕 u : L2Class 2 E) : X → E)

theorem rep_integral (u : L2Class 2 E) (x : X) :
    rep u x = ∫ ξ, kernel (2*π) ξ x • (𝓕 u : L2Class 2 E) ξ :=
  Sobolev.fourierInv_integral _ _

def derSymbol (i : Fin 2) (ξ : X) : ℂ := 2 * π * Complex.I * ξ i

theorem derSymbol_eq (i : Fin 2) (ξ : X) :
    Sobolev.symbol [axis i] ξ = derSymbol i ξ := by
  simp [Sobolev.symbol,derSymbol,axis,EuclideanSpace.inner_single_right]

namespace Localized

variable (h : Localized N j u)
include h

theorem rep_ae : rep u =ᵐ[volume] u := by
  have he := Sobolev.fourierInv_class_eq_ae (𝓕 u : L2Class 2 E) h.integrable
  rw [fourierInv_fourier_eq] at he
  exact he.symm

theorem rep_bound (x : X) : ‖rep u x‖ ≤ kernelConstant N * scale j * ‖u‖ := by
  have hi := h.integrable
  rw [rep_integral,← Sobolev.kernel_integral_congr hi.coeFn_toL1]
  refine (Sobolev.norm_kernel_integral_le _ _ _).trans ?_
  rw [Lp.norm_def,eLpNorm_congr_ae hi.coeFn_toL1]
  have hb := ENNReal.toReal_mono (by finiteness) h.frequency_one
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_pos (kernelConstant_pos N) (scale_pos j)).le,
    toReal_enorm] at hb
  exact hb

theorem infty : eLpNorm u ⊤ volume ≤ ENNReal.ofReal (kernelConstant N * scale j * ‖u‖) := by
  rw [← eLpNorm_congr_ae h.rep_ae]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall h.rep_bound)

theorem higher (s : ℝ) :
    ∃ f : H s E, f.frequency =ᵐ[volume] (𝓕 u : L2Class 2 E) := by
  let v := (𝓕 u : L2Class 2 E)
  obtain ⟨C,hC⟩ := (band_compact N j).exists_bound_of_continuousOn
    (Sobolev.weight_pow_growth (V := X) s).1.continuous.continuousOn
  have hw : MemLp (fun ξ => Sobolev.weight ξ ^ s • v ξ) 2 := by
    refine ((Lp.memLp v).const_smul C).mono
      (Sobolev.weighted_measurable s (Lp.memLp v).1) ?_
    filter_upwards [h] with ξ hξ
    rw [Pi.smul_apply]
    by_cases hm : ξ ∈ band N j
    · rw [norm_smul,norm_smul]
      exact mul_le_mul_of_nonneg_right ((hC ξ hm).trans (Real.le_norm_self C)) (norm_nonneg _)
    · rw [show v ξ = 0 from hξ hm,smul_zero,smul_zero]
  exact (Hs.existsUnique_of_frequency hw).exists

theorem rep_smooth : ContDiff ℝ ∞ (rep u) := by
  apply contDiff_infty.mpr
  intro k
  obtain ⟨f,hf⟩ := h.higher ((k:ℝ)+2)
  have he : rep u = f.representative := by
    funext x
    rw [rep_integral,Hs.representative_integral]
    exact Sobolev.kernel_integral_congr hf.symm _ _
  rw [he]
  exact Hs.representative_contDiff (by norm_num) _

theorem rep_derivative (x : X) (i : Fin 2) :
    fderiv ℝ (rep u) x (axis i) =
      ∫ ξ, kernel (2*π) ξ x • derSymbol i ξ • (𝓕 u : L2Class 2 E) ξ := by
  obtain ⟨f,hf⟩ := h.higher 3
  have he : rep u = f.representative := by
    funext y
    rw [rep_integral,Hs.representative_integral]
    exact Sobolev.kernel_integral_congr hf.symm _ _
  have hh := Hs.directional_integral (k := 1) (by norm_num) f
    (fun _ : Fin 1 => axis i) le_rfl x
  rw [show List.ofFn (fun _ : Fin 1 => axis i) = [axis i] by simp] at hh
  rw [he]
  refine hh.trans (integral_congr_ae ?_)
  filter_upwards [hf] with ξ hξ
  rw [hξ,derSymbol_eq]

end Localized
end Curvature.Sharp
