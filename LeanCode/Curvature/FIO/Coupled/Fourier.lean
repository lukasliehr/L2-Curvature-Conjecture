import Curvature.Fourier.Normalization.Basic

/-!
# Symmetric normalization of the angular-frequency transform

Definition `st:fio-b:coupled-setting`, part 1. Rescale the actual
Borel L² class, including the reciprocal factor in the inverse.
Both representatives below are specified only almost everywhere.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.FIO
open Sobolev (L2Class Domain pairing)


abbrev X := Domain 3
abbrev Scalar := L2Class 3 ℂ

variable {r : ℝ} (hr : 0 < r)

abbrev unitDilation : Scalar ≃ₗᵢ[ℂ] Scalar :=
  Fourier.Normalization.unitDilation hr

theorem unitDilation_apply (f : Scalar) :
    ⇑(unitDilation hr f) =ᵐ[volume] fun ξ => r ^ (-(3:ℝ)/2) • f (r⁻¹ • ξ) := by
  simpa only [Nat.cast_ofNat] using Fourier.Normalization.unitDilation_apply hr f

theorem unitDilation_inverse (f : Scalar) :
    (unitDilation hr).symm f = unitDilation (inv_pos.mpr hr) f :=
  Fourier.Normalization.unitDilation_inverse hr f

abbrev frequency : Scalar ≃ₗᵢ[ℂ] Scalar := Fourier.Normalization.frequency

theorem frequency_apply (f : Scalar) :
    ⇑(frequency f) =ᵐ[volume] fun ξ => (2 * π) ^ (-(3:ℝ)/2) • (𝓕 f) ((2 * π)⁻¹ • ξ) := by
  simpa only [Nat.cast_ofNat] using Fourier.Normalization.frequency_apply f

theorem frequency_pair (f g : Scalar) :
    pairing ℂ (frequency f) (frequency g) = pairing ℂ f g :=
  Fourier.Normalization.frequency_pair f g

theorem pairing_integral (f g : Scalar) :
    pairing ℂ f g = ∫ x, f x * star (g x) := by
  rw [pairing,L2.inner_def]
  simp only [RCLike.inner_apply]
  rfl

end Curvature.FIO
