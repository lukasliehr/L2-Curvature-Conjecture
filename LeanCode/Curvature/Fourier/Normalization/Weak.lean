import Curvature.Fourier.Normalization.Basic
import Curvature.Sobolev.Gradient

/-!
# Weak derivatives in angular frequency

For `st:fm085-1:fourier`, apply the same dilation to the two
Fourier classes in the existing weak derivative criterion. The
inverse dilation reflects a.e. equality back to the original classes.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Fourier.Normalization
open Sobolev (L2Class Domain pairing axis HasWeakDeriv)
open Angular.Frequency (scale scale_quasi)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {r : ℝ} (hr : 0 < r)

theorem unitDilation_iff {f : L2Class d E} {g : Domain d → E} :
    (⇑(unitDilation hr f) =ᵐ[volume] fun ξ => r ^ (-(d:ℝ)/2) • g (r⁻¹ • ξ)) ↔
      ⇑f =ᵐ[volume] g := by
  refine ⟨?_,unitDilation_rep hr⟩
  intro h
  have he : (f : Domain d → E) ∘ scale r =ᵐ[volume] g ∘ scale r := by
    filter_upwards [h,unitDilation_apply hr f] with ξ h₁ h₂
    exact smul_right_injective E (Real.rpow_pos_of_pos hr _).ne' (h₂.symm.trans h₁)
  simpa only [Function.comp_def,scale,inv_inv,inv_smul_smul₀ hr.ne'] using
    (scale_quasi (inv_pos.mpr hr)).ae_eq_comp he

private theorem rescale_symbol (f : Domain d → E) (i : Fin d) (ξ : Domain d) :
    (2 * π * Complex.I) • ((((2*π:ℝ)⁻¹ • ξ) i) • f ((2*π)⁻¹ • ξ)) =
      (Complex.I * (ξ i : ℂ)) • f ((2*π)⁻¹ • ξ) := by
  simp only [PiLp.smul_apply,smul_eq_mul,← Complex.coe_smul,← mul_smul,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  congr 1
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

variable [CompleteSpace E]

theorem frequency_partial_iff (i : Fin d) (f g : L2Class d E) :
    HasWeakDeriv volume ⊤ [axis i] f g ↔
    ⇑(frequency g) =ᵐ[volume] fun ξ => (Complex.I * (ξ i : ℂ)) • frequency f ξ := by
  rw [Sobolev.weak_coordinate_fourier,← unitDilation_iff scale_pos]
  have he : (fun ξ : Domain d => (2 * π) ^ (-(d:ℝ)/2) •
      ((2 * π * Complex.I) • ((((2*π:ℝ)⁻¹ • ξ) i) • (𝓕 f : L2Class d E) ((2*π)⁻¹ • ξ)))) =ᵐ[volume]
      (fun ξ : Domain d => (Complex.I * (ξ i : ℂ)) • frequency f ξ) := by
    filter_upwards [frequency_apply f] with ξ hξ
    rw [hξ,rescale_symbol,smul_comm]
  exact ⟨fun h => h.trans he,fun h => h.trans he.symm⟩

theorem frequency_partial (i : Fin d) {f f' : L2Class d E}
    (h : HasWeakDeriv volume ⊤ [axis i] f f') :
    ⇑(frequency f') =ᵐ[volume] fun ξ => (Complex.I * (ξ i : ℂ)) • frequency f ξ :=
  (frequency_partial_iff i f f').mp h

theorem exists_partial_iff (i : Fin d) (f : L2Class d E) :
    (∃ h : L2Class d E, HasWeakDeriv volume ⊤ [axis i] f h) ↔
      MemLp (fun ξ => (Complex.I * (ξ i : ℂ)) • frequency f ξ) 2 := by
  constructor
  · rintro ⟨h,hh⟩
    exact (Lp.memLp (frequency h)).ae_eq (frequency_partial i hh)
  · intro hm
    refine ⟨frequency.symm (hm.toLp _),(frequency_partial_iff i _ _).mpr ?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hm.coeFn_toLp

end Curvature.Fourier.Normalization
