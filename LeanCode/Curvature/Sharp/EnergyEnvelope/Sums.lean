import Curvature.Sharp.EnergyEnvelope.Time
import Curvature.Sharp.EnvelopeSum

/-!
# Summing the integrated and initial block energies

Time integration commutes with the nonnegative square sums. The
Cauchy–Schwarz step is on the block index, after the time norm.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.Energy
open Sobolev (L2Class Hs)
open Fourier.ProductL2 (slice mem_slice slice_square)
open Sequence (ellTwo)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {T : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (u : Energy T F) (C : Cutoff)
attribute [local instance] complete sepE sep

theorem square_integrated (a : ℝ) {v : ℝ → L2Class 2 F}
    (hv : AEStronglyMeasurable v (time T)) :
    (∑' j, ENNReal.ofReal (scale j ^ (2*a)) *
      eLpNorm (fun t => project C j (v t)) 2 (time T) ^ 2) ≤
    ENNReal.ofReal ((14:ℝ)^(2*|a|)) *
      ∫⁻ t, hSize a (𝓕 (v t) : L2Class 2 F) ^ 2 ∂time T := by
  let f (j : ℕ) (t : ℝ) := ENNReal.ofReal (scale j ^ (2*a)) * ‖project C j (v t)‖ₑ ^ 2
  have hm (j : ℕ) : AEMeasurable (f j) (time T) :=
    aemeasurable_const.mul
      (((project (E := F) C j).continuous.comp_aestronglyMeasurable hv).enorm.pow_const _)
  have he (j : ℕ) : ENNReal.ofReal (scale j ^ (2*a)) *
      eLpNorm (fun t => project C j (v t)) 2 (time T) ^ 2 = ∫⁻ t, f j t ∂time T := by
    rw [slice_square,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [he]
  rw [← lintegral_tsum hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun t => (project_square_sum C a (v t)).2

theorem dSize_sq :
    (∑' j, u.dSize C j ^ 2) ≤ eLpNorm u.dt 2 (slab T) ^ 2 := by
  have h := square_integrated C 0 u.dt_slice_mem.1
  have he (v : L2Class 2 F) : hSize 0 (𝓕 v : L2Class 2 F) = ‖v‖ₑ := by
    rw [← hSize_physical,hSize_frequency,← ofReal_norm,LinearIsometryEquiv.norm_map,ofReal_norm]
  rw [slab,← (mem_slice u.dt_measurable u.dt_mem).2,slice_square]
  simpa only [dSize,mul_zero,abs_zero,Real.rpow_zero,ENNReal.ofReal_one,one_mul,he] using! h

theorem spatialSize_sq :
    (∑' j, u.spatialSize C j ^ 2) ≤ 196 * eLpNorm u.space 2 (time T) ^ 2 := by
  have h := square_integrated C 1 u.value_mem.1
  have he : (∫⁻ t, hSize 1 (𝓕 (u.value t) : L2Class 2 F) ^ 2 ∂time T) =
      eLpNorm u.space 2 (time T) ^ 2 := by
    rw [slice_square]
    refine lintegral_congr_ae ?_
    filter_upwards [u.space_value] with t ht
    rw [← ht,hSize_congr _ (Hs.fourier_physical _ _),hSize_frequency]
  rw [he] at h
  norm_num [spatialSize,bandValue,mul_pow,← ENNReal.ofReal_pow (scale_pos _).le] at h ⊢
  exact h

theorem initial_sq :
    (∑' j, ENNReal.ofReal (scale j) * ‖u.bandValue C j 0‖ₑ ^ 2) ≤ 14 * ‖u.initial‖ₑ ^ 2 := by
  have h := (project_square_sum C (1/2) (u.value 0)).2
  have he : hSize (1/2) (𝓕 (u.value 0) : L2Class 2 F) = ‖u.initial‖ₑ := by
    rw [← u.initial_eq,hSize_congr _ (Hs.fourier_physical _ _),hSize_frequency]
  rw [he] at h
  norm_num [bandValue] at h ⊢
  exact h

theorem ellTwo_sq (A : ℕ → ℝ≥0∞) : ellTwo A ^ 2 = ∑' j, A j ^ 2 := by
  rw [ellTwo,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

theorem ellTwo_le {A : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (h : (∑' j, A j ^ 2) ≤ B ^ 2) :
    ellTwo A ≤ B := by
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,ellTwo_sq]
  exact h

theorem cross :
    (∑' j, u.dSize C j * u.spatialSize C j) ≤
      eLpNorm u.dt 2 (slab T) * (14 * eLpNorm u.space 2 (time T)) := by
  have hh : (∑' j, u.dSize C j * u.spatialSize C j) ≤
      ellTwo (u.dSize C) * ellTwo (u.spatialSize C) := by
    simpa only [lintegral_count,Pi.mul_apply,ENNReal.rpow_two,ellTwo] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count Real.HolderConjugate.two_two
        (measurable_of_countable (u.dSize C)).aemeasurable
        (measurable_of_countable (u.spatialSize C)).aemeasurable
  refine hh.trans (mul_le_mul' (ellTwo_le (u.dSize_sq C)) (ellTwo_le ?_))
  rw [mul_pow]
  norm_num
  exact u.spatialSize_sq C

theorem trace_sum :
    (∑' j, u.traceSize C j ^ 2) ≤
      14 * ‖u.initial‖ₑ ^ 2 + 28 * eLpNorm u.dt 2 (slab T) * eLpNorm u.space 2 (time T) := by
  refine (ENNReal.tsum_le_tsum (u.trace_bound C)).trans ?_
  rw [ENNReal.tsum_add]
  simp_rw [mul_assoc (2:ℝ≥0∞) (u.dSize C _)]
  rw [ENNReal.tsum_mul_left]
  refine add_le_add (u.initial_sq C) ((mul_le_mul_right (u.cross C) _).trans_eq ?_)
  ring

end Curvature.Sharp.Energy
