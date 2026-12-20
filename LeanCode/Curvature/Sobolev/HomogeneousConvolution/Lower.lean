import Curvature.Sobolev.HomogeneousConvolution.LowerDerivative
import Curvature.Sobolev.HomogeneousConvolution.Plancherel
import Curvature.Weighted.Basic

/-!
# Weak lower derivatives of a homogeneous convolution

Part of `sc:ce-radial:first-order`. The finite convolution identities are
proved for bounded-support L² inputs via Plancherel. The differentiated
kernels converge locally in L¹, giving local L² limits of the convolutions.
-/

noncomputable section

open MeasureTheory Filter Set Metric FourierTransform
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Radial

open Sobolev Dyadic

variable {K J f : X → ℂ} {d : ℕ} {γ : MultiIndex 3}

namespace Dyadic

/-- Weak differentiation passes through convolution of L¹ ∩ L² fields
provided the differentiated kernel also belongs to this intersection. -/
theorem convolve_weakPartial (h : HasWeakPartial ⊤ γ K J)
    (hiK : Integrable K) (hK : MemLp K 2) (hiJ : Integrable J) (hJ : MemLp J 2)
    (hi : Integrable f) (hf : MemLp f 2) :
    HasWeakPartial ⊤ γ (convolve K f) (convolve J f) := by
  have hw : HasWeakPartial ⊤ γ (hK.toLp K) (hJ.toLp J) :=
    HasWeakDeriv.congr h (ae_restrict_of_ae hK.coeFn_toLp.symm)
      (ae_restrict_of_ae hJ.coeFn_toLp.symm)
  have he := (weakPartial_fourier γ _ _).mp hw
  have hu := (young_two hiK hf).2.1
  have hv := (young_two hiJ hf).2.1
  have hu' : Integrable (convolve K f) :=
    hiK.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hi
  have hv' : Integrable (convolve J f) :=
    hiJ.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hi
  have hk (ξ) : 𝓕 (convolve K f) ξ = 𝓕 K ξ * 𝓕 f ξ :=
    Real.fourier_mul_convolution_eq hiK hi ξ
  have hj (ξ) : 𝓕 (convolve J f) ξ = 𝓕 J ξ * 𝓕 f ξ :=
    Real.fourier_mul_convolution_eq hiJ hi ξ
  refine HasWeakDeriv.congr ?_ (ae_restrict_of_ae hu.coeFn_toLp) (ae_restrict_of_ae hv.coeFn_toLp)
  apply (weakPartial_fourier γ _ _).mpr
  filter_upwards [he, integral_fourier_ae hK hiK, integral_fourier_ae hJ hiJ,
    integral_fourier_ae hu hu', integral_fourier_ae hv hv'] with ξ he' h₁ h₂ h₃ h₄
  rw [h₄, h₃, hj, hk, ← h₂, he', h₁, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem trunc_convolve_weak (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    {j : Fin 3} (hj : coordinateDirections γ = [Sobolev.axis j])
    (hi : Integrable f) (hf : MemLp f 2) (N : ℕ) :
    HasWeakPartial ⊤ γ (convolve (trunc K N) f) (convolve (truncPartial K j N) f) := by
  have h : ContDiff ℝ ∞ (trunc K N) := packet_smooth hc (scale_pos _) (scale_pos _)
  have hk : HasCompactSupport (trunc K N) := packet_compact K (scale_pos _) (scale_pos _)
  have hh : HasWeakPartial ⊤ γ (trunc K N) (truncPartial K j N) := by
    rw [HasWeakPartial, hj]
    exact hasWeakDeriv_of_contDiffOn (h.of_le (by simp)).contDiffOn _
  have hD : Continuous (truncPartial K j N) :=
    (h.continuous_fderiv (by simp)).clm_apply continuous_const
  exact convolve_weakPartial hh (trunc_integrable hc N)
    (h.continuous.memLp_of_hasCompactSupport hk) (truncPartial_integrable hc j N)
    (hD.memLp_of_hasCompactSupport (hk.fderiv_apply ℝ (Sobolev.axis j))) hi hf

end Dyadic

theorem homogeneous_lower_derivatives (hd : d=1 ∨ d=2) (hK : Homogeneous ((d:ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    (γ : MultiIndex 3) (hγ : (∑ j, γ j) < d)
    {f : X → ℂ} (hf : MemLp f 2) (hs : ∃ L : ℝ, ∀ᵐ x, L ≤ ‖x‖ → f x = 0) :
    let J := lowerKernel γ K
    HasWeakPartial ⊤ γ (convolve K f) (convolve J f) ∧ Weighted.LocalL2 ⊤ (convolve J f) := by
  obtain ⟨L,hL⟩ := hs
  have ht := local_convolution hd hK h0 hc hf hL
  by_cases hh : (∑ j, γ j) = 0
  · have he : coordinateDirections γ = [] :=
      List.length_eq_zero_iff.mp ((coordinateDirections_length _).trans hh)
    have hJ : lowerKernel γ K = K := by
      funext x
      by_cases hx : x = 0
      · simp [hx,h0]
      · rw [lowerKernel_off _ _ hx, he, directional]
    dsimp only
    rw [hJ, HasWeakPartial, he]
    exact ⟨HasWeakDeriv.refl ht.locallyIntegrable, fun A hA ha ↦ (ht A hA ha).1⟩
  have hd' : d = 2 := by omega
  subst d
  obtain ⟨j,hj⟩ := axis_of_length_one (γ := γ) (by omega)
  have ht' := local_convolution_of_L1_tendsto
    (lowerKernel_integrableOn_ball hd hK hc γ hγ) (truncPartial_integrable hc j)
    (truncPartial_local_L1 hK hc hj) hf hL
  exact ⟨HasWeakDeriv.closed (trunc_convolve_weak hc hj (bounded_input_integrable hf hL) hf)
    ht ht', fun A hA ha ↦ (ht' A hA ha).1⟩

end Curvature.Extension.Radial
