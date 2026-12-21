import Curvature.Analysis.CalderonZygmund.Interpolation.Basic
import Curvature.Extension.Radial.Convolution

/-!
# Squaring a one-sided Fourier component

Lemma 11.19 (`st:cz-a:interpolation`). In each half-space
the boundary convention is preserved by addition. The integral
convolution is absolutely convergent at every frequency. Its inverse
L² transform gives a representative of the pointwise square.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal Topology SchwartzMap Real RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.CZ
namespace Interpolation
open Extension.Radial (convolve fourier_convolution)
open Sobolev (integral_plancherel fourierInv_integral)

variable {v : X} {c : ℂ} {A : Set X} {F : X → ℂ}

theorem spectral_action (hv : ∀ ξ ∈ A, sign v ξ = c)
    (hz : ∀ ξ ∉ A, F ξ = 0) (hf : MemLp F 2 volume) :
    (signSymbol v).op (𝓕⁻ (hf.toLp F)) = c • (𝓕⁻ (hf.toLp F) : L2) := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  change 𝓕 ((signSymbol v).op _) = 𝓕 (c • (𝓕⁻ (hf.toLp F) : L2))
  have he := (signSymbol v).fourier_op (𝓕⁻ (hf.toLp F))
  rw [fourier_fourierInv_eq] at he
  rw [fourier_smul,fourier_fourierInv_eq]
  apply Lp.ext
  filter_upwards [he,hf.coeFn_toLp,Lp.coeFn_smul c (hf.toLp F)] with ξ h hF hc
  rw [h,hc,Pi.smul_apply,smul_eq_mul,hF]
  change sign v ξ * F ξ = _
  by_cases hx : ξ ∈ A
  · rw [hv _ hx]
  · rw [hz _ hx,mul_zero,mul_zero]

theorem convolution_zero (ha : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A)
    (hz : ∀ ξ ∉ A, F ξ = 0) : ∀ ξ ∉ A, convolve F F ξ = 0 := by
  intro ξ hξ
  have he (y : X) : F y * F (ξ-y) = 0 := by
    by_cases hy : y ∈ A
    · have h : ξ-y ∉ A := fun h => hξ (by simpa using ha _ hy _ h)
      rw [hz _ h,mul_zero]
    · rw [hz _ hy,zero_mul]
  simp [convolve,he]

theorem inverse_ae (hi : Integrable F) (hf : MemLp F 2 volume) :
    (𝓕⁻ (hf.toLp F) : L2) =ᵐ[volume] (𝓕⁻ F : X → ℂ) :=
  (integral_plancherel hi hf).2.trans (.of_forall fun x => (fourierInv_integral F x).symm)

theorem inverse_bounded (hi : Integrable F) (hf : MemLp F 2 volume) :
    MemLp (𝓕⁻ (hf.toLp F) : L2) ⊤ volume := by
  refine memLp_top_of_bound (Lp.memLp _).1 (∫ x, ‖F x‖) ?_
  filter_upwards [(integral_plancherel hi hf).2] with x hx
  rw [hx]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp)

theorem half_piece (hA : MeasurableSet A) (ha : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A)
    (hv : ∀ ξ ∈ A, sign v ξ = c) (φ : 𝓢(X,ℂ)) :
    ∃ a b : L2, (𝓕 a : L2) =ᵐ[volume] A.indicator φ ∧ MemLp a ⊤ volume ∧
      (signSymbol v).op a = c • a ∧ (signSymbol v).op b = c • b ∧
      ∀ᵐ x ∂volume, b x = (a x)^2 := by
  let F := A.indicator φ
  have hm : Measurable F := φ.continuous.measurable.indicator hA
  have hi : Integrable F := φ.integrable.indicator hA
  have hf : MemLp F 2 volume := (φ.memLp 2 volume).indicator hA
  have hz : ∀ ξ ∉ A, F ξ = 0 := fun _ h => indicator_of_notMem h _
  have hb (ξ) : ‖F ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
    refine le_trans ?_ (SchwartzMap.norm_le_seminorm ℝ φ ξ)
    by_cases h : ξ ∈ A <;> simp [F,h]
  obtain ⟨_,_,hj,hg,he⟩ := fourier_convolution hm hm hi hi hb
  refine ⟨𝓕⁻ (hf.toLp F),𝓕⁻ (hg.toLp _),?_,inverse_bounded hi hf,spectral_action hv hz hf,
    spectral_action hv (convolution_zero ha hz) hg,?_⟩
  · rw [fourier_fourierInv_eq]
    exact hf.coeFn_toLp
  · filter_upwards [inverse_ae hi hf,inverse_ae hj hg] with x hx hx'
    rw [hx,hx',Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,he,sq]

end Interpolation
end Curvature.Elliptic.CZ
