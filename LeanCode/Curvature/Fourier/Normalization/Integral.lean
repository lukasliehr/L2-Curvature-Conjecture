import Curvature.Fourier.Normalization.Basic
import Curvature.Sobolev.IntegralPlancherel

/-!
# Continuous representatives for both signs

Lemma 63.1 (`st:fm085-1:fourier`). For the inverse, dilate the
input before applying the ordinary unitary inverse. The same
Lebesgue substitution supplies the normalizing constant.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Fourier.Normalization
open Sobolev (L2Class Domain pairing kernel)
open Angular.Frequency (scale scale_quasi scale_volume)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {f : Domain d → E} {r : ℝ}

def representative (ε : ℝ) (f : Domain d → E) (x : Domain d) :=
  (2 * π) ^ (-(d:ℝ)/2) • ∫ ξ, kernel ε ξ x • f ξ

theorem representative_apply (ε : ℝ) (f : Domain d → E) (x : Domain d) :
    representative ε f x = (2 * π) ^ (-(d:ℝ)/2) •
      ∫ ξ, Complex.exp (↑(ε * ⟪x,ξ⟫_ℝ) * Complex.I) • f ξ := by
  unfold representative
  simp_rw [kernel,real_inner_comm x]

theorem scaled_integral (hr : 0 < r) (hf : Integrable f) :
    Integrable (fun ξ => f (r⁻¹ • ξ)) ∧ (∫ ξ, f (r⁻¹ • ξ)) = (r ^ d) • ∫ ξ, f ξ := by
  have hm := scale_volume (V := Domain d) hr
  simp only [Domain,finrank_euclideanSpace_fin] at hm
  have hi : Integrable f (volume.map (scale r)) := by
    rw [hm.map_eq]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hi.comp_measurable hm.measurable,?_⟩
  have he := integral_map hm.aemeasurable hi.aestronglyMeasurable
  rw [hm.map_eq,integral_smul_measure,ENNReal.toReal_ofReal (pow_pos hr d).le] at he
  exact he.symm

private theorem scale_kernel (x ξ : Domain d) :
    kernel (-2 * π) ξ ((2*π:ℝ)⁻¹ • x) = kernel (-1) ξ x := by
  rw [kernel,kernel,real_inner_smul_right,neg_mul,neg_mul,neg_one_mul,
    mul_inv_cancel_left₀ scale_pos.ne']

theorem continuous_neg (hf : Integrable f) : Continuous (representative (-1) f) := by
  let h := (memLp_one_iff_integrable.mpr hf).toLp f
  have he : representative (-1) f = fun x =>
      (2*π) ^ (-(d:ℝ)/2) • 𝓕 (h : Domain d → E) ((2 * π)⁻¹ • x) := by
    funext x
    rw [representative,Sobolev.fourier_integral]
    simp_rw [scale_kernel]
    exact congrArg ((2*π) ^ (-(d:ℝ)/2) • ·)
      (Sobolev.kernel_integral_congr (memLp_one_iff_integrable.mpr hf).coeFn_toLp.symm _ _)
  rw [he]
  have hh : Continuous (fun x : Domain d => (2 * π)⁻¹ • x) := by fun_prop
  exact ((Sobolev.continuous_fourier_pair h).1.comp hh).const_smul ((2*π)^(-(d:ℝ)/2))

theorem continuous_pos (hf : Integrable f) : Continuous (representative 1 f) := by
  have he : representative 1 f = fun x => representative (-1) f (-x) := by
    funext x
    simp [representative,kernel]
  rw [he]
  exact (continuous_neg hf).comp (show Continuous (fun x : Domain d => -x) by fun_prop)

variable [CompleteSpace E]

theorem forward_integral (hf : Integrable f) (hm : MemLp f 2) :
    Continuous (representative (-1) f) ∧
    ⇑(frequency (hm.toLp f)) =ᵐ[volume] representative (-1) f := by
  refine ⟨continuous_neg hf,(unitDilation_rep scale_pos (Sobolev.integral_plancherel hf hm).1).trans
    (.of_forall fun x => ?_)⟩
  simp only [representative,scale_kernel]

private theorem factor (hr : 0 < r) (d : ℕ) :
    r ^ ((d:ℝ)/2) * (r⁻¹)^d = r ^ (-(d:ℝ)/2) := by
  rw [inv_pow,← Real.rpow_natCast,← Real.rpow_neg hr.le,← Real.rpow_add hr]
  congr 1
  ring

omit [CompleteSpace E] in
theorem inverse_dilation (hr : 0 < r) (u : L2Class d E) :
    ⇑((unitDilation hr).symm u) =ᵐ[volume] fun ξ => r ^ ((d:ℝ)/2) • u (r • ξ) := by
  rw [unitDilation_inverse]
  simpa only [Real.inv_rpow hr.le,neg_div,Real.rpow_neg hr.le,inv_inv]
    using unitDilation_apply (inv_pos.mpr hr) u

theorem inverse_integral (hf : Integrable f) (hm : MemLp f 2) :
    Continuous (representative 1 f) ∧
    ⇑(frequency.symm (hm.toLp f)) =ᵐ[volume] representative 1 f := by
  let u := (unitDilation scale_pos).symm (hm.toLp f)
  let c := (2*π) ^ ((d:ℝ)/2)
  have he : ⇑u =ᵐ[volume] fun ξ => c • f ((2*π:ℝ) • ξ) := by
    refine (inverse_dilation scale_pos _).trans ?_
    have h := (scale_quasi (inv_pos.mpr scale_pos)).ae_eq_comp hm.coeFn_toLp
    simp only [scale,inv_inv,Function.comp_def] at h
    exact h.mono fun ξ hξ => congrArg (c • ·) hξ
  have hi : Integrable (u : Domain d → E) := by
    have hu := (scaled_integral (inv_pos.mpr scale_pos) hf).1
    rw [inv_inv] at hu
    exact (hu.smul c).congr he.symm
  refine ⟨continuous_pos hf,(Sobolev.fourierInv_class_eq_ae u hi).trans (.of_forall fun x => ?_)⟩
  rw [Sobolev.fourierInv_integral,Sobolev.kernel_integral_congr he]
  have hK (ξ : Domain d) : kernel (2*π) ξ x • c • f ((2*π:ℝ) • ξ) =
      c • kernel 1 ((2*π:ℝ) • ξ) x • f ((2*π:ℝ) • ξ) := by
    rw [smul_comm,kernel,kernel,real_inner_smul_left,one_mul]
  have hs := (scaled_integral (inv_pos.mpr scale_pos)
    (Sobolev.integrable_kernel_smul hf 1 x)).2
  rw [inv_inv] at hs
  simp_rw [hK]
  rw [integral_smul,hs,smul_smul,representative]
  exact congrArg (· • (∫ ξ, kernel 1 ξ x • f ξ)) (factor scale_pos d)

end Curvature.Fourier.Normalization
