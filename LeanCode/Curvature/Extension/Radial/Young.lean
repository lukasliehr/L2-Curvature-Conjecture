import Curvature.Extension.Radial.Convolution
import Curvature.Extension.Radial.Notation
import Curvature.Fourier.Background.MixedIntegral

/-!
# The local Young estimate used by the homogeneous convolutions

The proof applies the already established mixed integral inequality to the
joint kernel. It also bounds the integral of the absolute value of each section.
-/

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Radial

theorem convolution_mixedSize {K f : X → ℂ} (hK : Integrable K)
    (hf : MemLp f 2) :
    Fourier.mixedSize volume volume 2 (fun p : X × X => K p.2 * f (p.1 - p.2)) =
      eLpNorm K 1 volume * eLpNorm f 2 volume := by
  unfold Fourier.mixedSize
  have he (y : X) :
      (∫⁻ x, ‖K y * f (x - y)‖ₑ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) =
        ‖K y‖ₑ * eLpNorm f 2 volume := by
    have H := eLpNorm_const_smul (K y) (f ∘ (fun x => x - y)) 2 volume
    rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (measurePreserving_sub_right volume y)] at H
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)] at H
    exact H
  simp_rw [he]
  rw [lintegral_mul_const'' _ hK.aestronglyMeasurable.enorm, eLpNorm_one_eq_lintegral_enorm]

theorem young_two {K f : X → ℂ} (hK : Integrable K) (hf : MemLp f 2) :
    (∀ᵐ x, Integrable (fun z => K z * f (x - z))) ∧ MemLp (convolve K f) 2 ∧
    eLpNorm (convolve K f) 2 volume ≤ eLpNorm K 1 volume * eLpNorm f 2 volume := by
  have hm := hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
    hf.aestronglyMeasurable
  have h := convolution_mixedSize hK hf
  have hfin := h.trans_lt (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hK).2 hf.2)
  obtain ⟨_, _, hi, hm', _, h₁, h₂, _, _⟩ :=
    Fourier.mixed_integral (p := 2) (by norm_num) (by simp) hm hfin
  exact ⟨hi, hm', h₁.trans (h₂.trans_eq h)⟩

end Curvature.Extension.Radial
