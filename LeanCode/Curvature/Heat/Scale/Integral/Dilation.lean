import Curvature.Heat.Scale.Integral.Basic
import Curvature.Heat.Dilation

/-!
# Dilation at a positive spectral value

The Jacobian of the dilation by the positive square root cancels
the extra spectral factor. At the endpoint zero the truncated
symbol vanishes and the dilation is never used.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Heat.Scale

open Interpolation (kernel c)

open Interpolation (integrable_kernel c_pos)

variable {s : ℝ} {y : Y}

def scaled (s : ℝ) (y : Y) (t : ℝ) := (y:ℝ) ^ s * integrand s t y

theorem g_integral (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) (y : Y) :
    g s n y = ∫ t in cut n, scaled s y t := by
  rw [g_apply hs,k_apply,← integral_const_mul]
  rfl

theorem dilate (s : ℝ) (hy : 0 < (y:ℝ)) {t : ℝ} (ht : 0 < t) :
    √(y:ℝ) * scaled s y (√(y:ℝ) * t) = kernel s t := by
  have ha := Real.sqrt_pos.mpr hy
  have hb : (√(y:ℝ)) ^ (1-2*s) = √(y:ℝ) / (y:ℝ)^s := by
    rw [Real.rpow_sub ha,Real.rpow_one,Real.rpow_mul ha.le,Real.rpow_two,Real.sq_sqrt hy.le]
  rw [scaled,integrand_apply s (mul_pos ha ht),Real.mul_rpow ha.le ht.le,hb,mul_pow,
    Real.sq_sqrt hy.le,kernel]
  have hu := Real.rpow_pos_of_pos hy s
  rw [← mul_one_add]
  field_simp
  ring_nf
  exact Real.sq_sqrt hy.le

theorem scaled_integral (hs : s ∈ Ioo (0:ℝ) 1) (hy : 0 < (y:ℝ)) :
    IntegrableOn (scaled s y) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), scaled s y t) = c s := by
  have hp := Real.sqrt_pos.mpr hy
  have hi : IntegrableOn (fun t => scaled s y (√(y:ℝ) * t)) (Ioi 0) := by
    refine ((integrable_kernel hs).const_mul (√(y:ℝ))⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← dilate s hy ht,inv_mul_cancel_left₀ hp.ne']
  have hv := (integrableOn_Ioi_comp_mul_left_iff (scaled s y) 0 hp).mp hi
  rw [mul_zero] at hv
  refine ⟨hv,(time_dilation_on hv hp).2.symm.trans ?_⟩
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => dilate s hy ht

theorem g_limit (hs : s ∈ Ioo (0:ℝ) 1) (hy : 0 < (y:ℝ)) :
    Tendsto (fun n => g s n y) atTop (𝓝 (c s)) := by
  obtain ⟨hi,he⟩ := scaled_integral hs hy
  have ht := tendsto_setIntegral_of_monotone cut_measurable cut_mono
    (f := scaled s y) (μ := volume) (by rwa [iUnion_cut])
  rw [iUnion_cut,he] at ht
  simpa only [g_integral hs] using ht

theorem k_one_limit (hs : s ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => k s n endpoint) atTop (𝓝 (c s)) := by
  simpa only [g_one hs] using g_limit hs (y := endpoint) zero_lt_one

theorem g_le (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) (y : Y) : g s n y ≤ c s := by
  rcases y.property.1.eq_or_lt with h|h
  · rw [g_zero hs n h.symm]
    exact (c_pos hs).le
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (g_limit hs h) ?_
  filter_upwards [eventually_ge_atTop n] with m hm using g_mono hs hm y

end Curvature.Heat.Scale
