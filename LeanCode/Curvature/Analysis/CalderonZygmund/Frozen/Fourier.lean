import Curvature.Analysis.CalderonZygmund.Frozen.Pull

/-!
# Fourier substitution for symmetric coordinate changes

For `st:cz-b:frozen`, the pointwise integral formula on integrable
classes extends to the original L² space by density. The inverse
coordinate change acts on the Fourier variable.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

variable (U : X ≃L[ℝ] X) (hu : ∀ x y, ⟪U x,y⟫ = ⟪x,U y⟫)

private theorem comp_integrable {f : X → ℂ} (hf : Integrable f) : Integrable (f ∘ U) := by
  simpa only [add_zero] using! (affine_integrable U.toLinearEquiv 0 hf).1

include hu

theorem fourier_substitution {f : X → ℂ} (hf : Integrable f) (ξ : X) :
    𝓕 (f ∘ U) ξ = (jac U : ℂ) * 𝓕 f (U.symm ξ) := by
  have he (x : X) : Sobolev.kernel (-2*π) (U x) (U.symm ξ) =
      Sobolev.kernel (-2*π) x ξ := by
    rw [Sobolev.kernel,Sobolev.kernel,hu,ContinuousLinearEquiv.apply_symm_apply]
  have hi := (affine_integrable U.toLinearEquiv 0
    (Sobolev.integrable_kernel_smul hf (-2*π) (U.symm ξ))).2
  rw [Sobolev.fourier_integral,Sobolev.fourier_integral]
  change (∫ x, Sobolev.kernel (-2*π) (U x + 0) (U.symm ξ) • f (U x + 0)) =
    jac U • (∫ y, Sobolev.kernel (-2*π) y (U.symm ξ) • f y) at hi
  simp only [add_zero,he,Complex.real_smul] at hi
  exact hi

private theorem fourier_pull_integrable (f : L2) (hf : Integrable (f : X → ℂ)) :
    𝓕 (pull U 2 f) = (jac U : ℂ) • pull U.symm 2 (𝓕 f) := by
  have hm := pull_ae U f
  have ha := (comp_integrable U hf).congr hm.symm
  have he := (quasi U.symm).ae_eq_comp (Sobolev.fourier_class_eq_ae f hf)
  apply Lp.ext
  filter_upwards [Sobolev.fourier_class_eq_ae _ ha,
    Lp.coeFn_smul (jac U : ℂ) (pull U.symm 2 (𝓕 f)),pull_ae U.symm (𝓕 f : L2),he]
    with ξ h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.smul_apply,h₃,h₄,Real.fourier_congr_ae hm]
  exact fourier_substitution U hu hf ξ

theorem fourier_pull (f : L2) :
    𝓕 (pull U 2 f) = (jac U : ℂ) • pull U.symm 2 (𝓕 f) := by
  let L := (Lp.fourierTransformₗᵢ X ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have he : L ∘L pull U 2 = (jac U : ℂ) • (pull U.symm 2 ∘L L) := by
    apply Sobolev.fourier_extension_unique
    intro φ
    exact fourier_pull_integrable U hu _ (φ.integrable.congr (φ.coeFn_toLp 2).symm)
  exact DFunLike.congr_fun he f

theorem fourier_pull_ae (f : L2) :
    (𝓕 (pull U 2 f) : L2) =ᵐ[volume]
      fun ξ => (jac U : ℂ) * (𝓕 f : L2) (U.symm ξ) := by
  rw [fourier_pull U hu]
  exact (Lp.coeFn_smul _ _).trans ((pull_ae U.symm (𝓕 f : L2)).const_smul _)

end Curvature.Elliptic.CZ.Frozen
