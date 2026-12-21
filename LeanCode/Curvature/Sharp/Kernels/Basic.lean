import Curvature.Sharp.Resolution.Bands
import Curvature.Analysis.FiniteHolder
import Curvature.Measure.BallVolume
import Curvature.Sobolev.ThreeSmooth
import Curvature.Sobolev.RealEmbedding

/-!
# Frequency support and the planar area factor

The constants are independent of the dimension of the value space.
Use the actual disk of radius 2^N times the dyadic scale.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]

def kernelConstant (N : ℕ) := scale N * max (max 1 (2*π)) (√π)

theorem scale_le_kernelConstant (N : ℕ) : scale N ≤ kernelConstant N :=
  le_mul_of_one_le_right (scale_pos N).le ((le_max_left _ _).trans (le_max_left _ _))

theorem kernelConstant_pos (N : ℕ) : 0 < kernelConstant N :=
  (scale_pos N).trans_le (scale_le_kernelConstant N)

theorem gradient_constant (N j : ℕ) :
    2*π * (scale N * scale j) ≤ kernelConstant N * scale j := by
  rw [← mul_assoc,mul_comm (2*π)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _)) (scale_pos _).le)
    (scale_pos _).le

theorem disk_constant (N j : ℕ) :
    volume (closedBall (0:X) (scale N * scale j)) ^ (1/2:ℝ) ≤
      ENNReal.ofReal (kernelConstant N * scale j) := by
  have hr := mul_pos (scale_pos N) (scale_pos j)
  rw [EuclideanSpace.volume_closedBall_fin_two,← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.sqrt_eq_rpow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le,mul_right_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (scale_pos N).le) (scale_pos j).le)

namespace Kernels

theorem supported_norm {f : X → E} (h : ∀ᵐ ξ ∂volume, ξ ∉ band N j → f ξ = 0)
    (p : ℝ≥0∞) :
    eLpNorm f p volume =
      eLpNorm f p (volume.restrict (closedBall (0:X) (scale N * scale j))) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall]
  apply eLpNorm_congr_ae
  filter_upwards [h] with ξ hξ
  by_cases hm : ξ ∈ closedBall (0:X) (scale N * scale j)
  · exact (indicator_of_mem hm f).symm
  rw [indicator_of_notMem hm]
  exact hξ (fun hh => hm (mem_closedBall_zero_iff.mpr hh.1))

theorem supported_two {f : X → E} {C : ℝ}
    (h : ∀ᵐ ξ ∂volume, ξ ∉ band N j → f ξ = 0)
    (hb : ∀ᵐ ξ ∂volume, ‖f ξ‖ ≤ C) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (kernelConstant N * scale j) * ENNReal.ofReal C := by
  rw [supported_norm h]
  refine (eLpNorm_le_of_ae_bound (p := 2) (ae_restrict_of_ae hb)).trans ?_
  rw [Measure.restrict_apply_univ,ENNReal.toReal_ofNat,← one_div]
  exact mul_le_mul_left (disk_constant N j) _

theorem supported_one {f : X → E}
    (h : ∀ᵐ ξ ∂volume, ξ ∉ band N j → f ξ = 0) (hm : MemLp f 2) :
    eLpNorm f 1 volume ≤ ENNReal.ofReal (kernelConstant N * scale j) * eLpNorm f 2 volume := by
  rw [supported_norm h 1,supported_norm h 2]
  refine (eLpNorm_restrict_le_of_le (by norm_num : (1:ℝ≥0∞) ≤ 2)
    hm.1.restrict).trans ?_
  rw [ENNReal.toReal_one,ENNReal.toReal_ofNat,show (1/1-1/2:ℝ) = 1/2 by norm_num]
  exact mul_le_mul_left (disk_constant N j) _

end Kernels

variable [InnerProductSpace ℂ E] [CompleteSpace E] {u : L2Class 2 E}

theorem Localized.frequency_one (h : Localized N j u) :
    eLpNorm (𝓕 u : L2Class 2 E) 1 volume ≤
      ENNReal.ofReal (kernelConstant N * scale j) * ‖u‖ₑ := by
  refine (Kernels.supported_one h (Lp.memLp (𝓕 u : L2Class 2 E))).trans_eq ?_
  rw [← Lp.enorm_def,← ofReal_norm,Lp.norm_fourier_eq,ofReal_norm]

theorem Localized.integrable (h : Localized N j u) : Integrable (𝓕 u : L2Class 2 E) := by
  rw [← memLp_one_iff_integrable]
  exact ⟨Lp.aestronglyMeasurable _,h.frequency_one.trans_lt (by finiteness)⟩

end Curvature.Sharp
