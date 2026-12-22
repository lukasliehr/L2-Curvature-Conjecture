import Curvature.Strichartz.Potential.Bounds

/-!
# The exact time convolution

Part 6, `sc:strichartz:time-HLS`. Extension of the input by zero reduces the convolution on an
interval to the fractional integral of order `1/2` on the line, at `4/3` and `4`. The constant
does not depend on the interval. The proof only uses that the interval is measurable.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Strichartz

/-- `|t-s|^{-1/2}`, with value zero on the diagonal. -/
def timeKernel (t s : ℝ) : ℝ := kernel (1/2) (t-s)

theorem timeKernel_self (t : ℝ) : timeKernel t t = 0 := by rw [timeKernel, sub_self, kernel_zero]

theorem timeKernel_of_ne {t s : ℝ} (h : t ≠ s) : timeKernel t s = |t-s| ^ (-(1/2) : ℝ) := by
  rw [timeKernel, kernel_away _ (sub_ne_zero.mpr h), Module.finrank_self, Real.norm_eq_abs]
  norm_num

/-- The convolution of the absolute value, an extended number for every `t`. -/
def timeAbsolute (I : Set ℝ) (b : ℝ → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in I, ENNReal.ofReal (timeKernel t s) * ‖b s‖ₑ

/-- The complex convolution, zero where the absolute integral diverges. -/
def timeConvolution (I : Set ℝ) (b : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s in I, (timeKernel t s : ℂ) * b s

/-- The constant `C_* = C_{1,1/2,4/3}` of the fractional integral. -/
def timeCost : ℝ := hlsCost ℝ (1/2) (4/3)

private theorem four_thirds : ENNReal.ofReal (4/3) = 4/3 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

private theorem target_four :
    ENNReal.ofReal (target (Module.finrank ℝ ℝ) (1/2) (4/3)) = 4 := by
  rw [Module.finrank_self, target, ← ENNReal.ofReal_ofNat 4]
  congr 1
  norm_num

private theorem range : (4/3 : ℝ) < (Module.finrank ℝ ℝ : ℝ) / (1/2) := by
  rw [Module.finrank_self]
  norm_num

theorem timeCost_pos : 0 < timeCost := hlsCost_pos (by norm_num) (by norm_num) range

variable {I : Set ℝ} (b : ℝ → ℂ)

theorem absolute_indicator (hI : MeasurableSet I) (t : ℝ) :
    absolute (1/2) (I.indicator b) t = timeAbsolute I b t := by
  rw [absolute, timeAbsolute, ← lintegral_indicator hI]
  refine lintegral_congr fun s => ?_
  by_cases h : s ∈ I
  · rw [indicator_of_mem h, indicator_of_mem h, timeKernel]
  · rw [indicator_of_notMem h, indicator_of_notMem h, enorm_zero, mul_zero]

theorem potential_indicator (hI : MeasurableSet I) (t : ℝ) :
    potential (1/2) (I.indicator b) t = timeConvolution I b t := by
  rw [potential, timeConvolution, ← integral_indicator hI]
  refine integral_congr_ae (.of_forall fun s => ?_)
  by_cases h : s ∈ I
  · simp only [sectionValue, indicator_of_mem h, timeKernel]
  · simp only [sectionValue, indicator_of_notMem h, mul_zero]

/-- **Corollary `sc:strichartz:time-HLS`.** -/
theorem time_hls {b : ℝ → ℂ} (hI : I.OrdConnected) (hb : MemLp b (4/3) (volume.restrict I)) :
    (∀ᵐ t ∂volume.restrict I, timeAbsolute I b t < ⊤) ∧
    MemLp (timeConvolution I b) 4 (volume.restrict I) ∧
    eLpNorm (timeConvolution I b) 4 (volume.restrict I) ≤
      eLpNorm (fun t => (timeAbsolute I b t).toReal) 4 (volume.restrict I) ∧
    eLpNorm (fun t => (timeAbsolute I b t).toReal) 4 (volume.restrict I) ≤
      ENNReal.ofReal timeCost * eLpNorm b (4/3) (volume.restrict I) := by
  have hm := hI.measurableSet
  rw [← four_thirds] at hb ⊢
  have h := hls_bound (E := ℝ) (α := 1/2) (p := 4/3) (by norm_num)
    (by rw [Module.finrank_self]; norm_num) (by norm_num) range
    ((memLp_indicator_iff_restrict hm).mpr hb)
  have ha : absolute (1/2) (I.indicator b) = timeAbsolute I b :=
    funext (absolute_indicator b hm)
  have hp : potential (1/2) (I.indicator b) = timeConvolution I b :=
    funext (potential_indicator b hm)
  obtain ⟨_,_,h₁,h₂,h₃,_,_,h₄⟩ := h
  rw [target_four] at h₃ h₄
  simp only [ha, hp] at h₁ h₂ h₃ h₄
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hm] at h₄
  exact ⟨ae_restrict_of_ae h₁, h₃.restrict I, eLpNorm_mono fun t =>
      (h₂ t).trans_eq (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm,
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h₄⟩

end Curvature.Strichartz
