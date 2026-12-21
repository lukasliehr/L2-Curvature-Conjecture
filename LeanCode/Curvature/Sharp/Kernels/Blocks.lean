import Curvature.Sharp.Resolution.Real
import Curvature.Sharp.Kernels.Basic

/-!
# L² self-adjointness and the L¹ input estimate

The L¹ assertion works for any common Fourier realization
of the given integrable function. It uses only the low disk
bound on the support of the symbol.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]
open Sobolev (Complexified embedL2)
open scoped InnerProductSpace

variable (C : Cutoff)
section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem norm_project_le (j : ℕ) (u : L2Class 2 E) : ‖project C j u‖ ≤ ‖u‖ := by
  rw [← Lp.norm_fourier_eq (project C j u),← Lp.norm_fourier_eq u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [project_fourier C j u] with ξ h
  rw [h,norm_smul,Real.norm_of_nonneg (p_range C j ξ).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (p_range C j ξ).2

theorem project_contraction (j : ℕ) : ‖project (E := E) C j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]; exact norm_project_le C j u

theorem project_selfAdjoint (j : ℕ) : IsSelfAdjoint (project (E := E) C j) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪project C j u,v⟫_ℂ = ⟪u,project C j v⟫_ℂ
  rw [← Lp.inner_fourier_eq (project C j u) v,← Lp.inner_fourier_eq u (project C j v),
    L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [project_fourier C j u,project_fourier C j v] with ξ hu hv
  rw [hu,hv,← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]

theorem block_integral_bound (j : ℕ) {s : ℝ} (f : H s E)
    (u : Lp E 1 (volume : Measure X)) (hf : f.frequency =ᵐ[volume] 𝓕 (u : X → E)) :
    ‖block C j f‖ ≤ kernelConstant 1 * scale j * ‖u‖ := by
  have hc := mul_pos (kernelConstant_pos 1) (scale_pos j)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (norm_nonneg _))).mp
  rw [ofReal_norm,block_norm,ENNReal.ofReal_mul hc.le]
  refine Kernels.supported_two (N := 1) (j := j) ?_ ?_
  · filter_upwards with ξ h
    rw [show p C j ξ = 0 from by_contra fun hp => h (p_mem C hp),zero_smul]
  · filter_upwards [hf] with ξ h
    rw [h,norm_smul,Real.norm_of_nonneg (p_range C j ξ).1,Sobolev.fourier_integral]
    exact (mul_le_of_le_one_left (norm_nonneg _) (p_range C j ξ).2).trans
      (Sobolev.norm_kernel_integral_le _ _ _)

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem norm_realProject_le (j : ℕ) (u : L2Class 2 E) : ‖realProject C j u‖ ≤ ‖u‖ := by
  rw [← Sobolev.norm_embedL2 (realProject C j u),embed_realProject,← Sobolev.norm_embedL2 u]
  exact norm_project_le C j _

theorem realProject_contraction (j : ℕ) : ‖realProject (E := E) C j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]; exact norm_realProject_le C j u

theorem realProject_selfAdjoint (j : ℕ) : IsSelfAdjoint (realProject (E := E) C j) := by
  letI := FiniteDimensional.complete ℝ E
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪realProject C j u,v⟫_ℝ = ⟪u,realProject C j v⟫_ℝ
  apply Complex.ofReal_injective
  rw [← Symbol.inner_embed,← Symbol.inner_embed,embed_realProject,embed_realProject]
  exact (project_selfAdjoint C j).isSymmetric _ _

end Real
end Curvature.Sharp
