import Curvature.Graph.Heights.Extension.Compact

/-!
# The two Hilbert weights on one compact set

Control of the real Fourier sum and of the exterior weighted
sum from the same L⁴ coordinate estimate in `st:fd030-3:heights`.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Compact
open Weighted (LocalSobolev derivative JetIndex Region vol)
open Sobolev (axis)
open Mixed (unitIndex)
open Labels.Compact (length)
open Extension.Ball.Density (eLpNorm_gradient_le_sum)

set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

open Weighted (factor weightedPartial normSq)
open Weighted.Elliptic (coreSq)

variable {K : Set X}

theorem compact_two (hk : IsCompact K) (δ : ℝ) (a : JetIndex 2) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {f : X → ℝ}, LocalSobolev ⊤ 2 f → (∀ x ∉ K, f x = 0) →
      eLpNorm (derivative ⊤ a.val f) 2 volume ≤ B * weakSize ⊤ 4 f univ ∧
      eLpNorm (weightedPartial ⊤ δ a.val f) 2 (vol ⊤) ≤ B * weakSize ⊤ 4 f univ := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (Weighted.factor_smooth δ a.val).continuous.continuousOn
  let t := volume K ^ (1 / (2:ℝ≥0∞).toReal - 1 / (4:ℝ≥0∞).toReal)
  have ht : t < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hk.measure_lt_top.ne
  refine ⟨t + ENNReal.ofReal C * t,by finiteness,fun {f} hf hz => ?_⟩
  let g := derivative ⊤ a.val f
  have he := supported_partial hf hk.isClosed hz a
  have hm := (hf.derivative_local a).aestronglyMeasurable
  rw [Weighted.vol_top] at hm
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have hh : eLpNorm g 2 volume ≤ t * weakSize ⊤ 4 f univ := by
    have hu := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num : (2:ℝ≥0∞) ≤ 4) (hm.restrict (s := K))
    rw [Measure.restrict_apply_univ,mul_comm] at hu
    rw [eLpNorm_congr_ae he,eLpNorm_indicator_eq_eLpNorm_restrict hk.measurableSet]
    refine hu.trans (mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_) _)
    rw [weakSize,Measure.restrict_univ]
    exact Finset.single_le_sum (f := fun b : JetIndex 2 => eLpNorm
      (derivative ⊤ b.val f) 4 volume) (fun _ _ => zero_le) (Finset.mem_univ _)
  have hb : ∀ᵐ x ∂volume, ‖weightedPartial ⊤ δ a.val f x‖ ≤ C * ‖g x‖ := by
    filter_upwards [he] with x hx
    rw [weightedPartial,norm_smul]
    by_cases h : x ∈ K
    · exact mul_le_mul_of_nonneg_right (hC x h) (norm_nonneg _)
    · rw [indicator_of_notMem h] at hx
      simp [g,hx]
  rw [add_mul,Weighted.vol_top]
  refine ⟨hh.trans le_self_add,le_trans ?_ le_add_self⟩
  rw [mul_assoc]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb 2).trans (mul_le_mul_right hh _)

theorem compact_squares (hk : IsCompact K) (δ : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {f : X → ℝ}, LocalSobolev ⊤ 2 f → (∀ x ∉ K, f x = 0) →
      coreSq 2 f ≤ B * weakSize ⊤ 4 f univ ^ 2 ∧
      normSq ⊤ 2 δ f ≤ B * weakSize ⊤ 4 f univ ^ 2 := by
  choose B hB hb using compact_two hk δ
  let L (a : JetIndex 2) := (Sobolev.coefficient 2 a.val : ℝ≥0∞) * B a ^ 2
  have hl (a) : L a < ⊤ := ENNReal.mul_lt_top (by finiteness) (by have := hB a; finiteness)
  have hr (a) : B a ^ 2 < ⊤ := by have := hB a; finiteness
  refine ⟨(∑ a, L a) + ∑ a, B a ^ 2,ENNReal.add_lt_top.mpr
    ⟨ENNReal.sum_lt_top.mpr (fun _ _ => hl _),ENNReal.sum_lt_top.mpr (fun _ _ => hr _)⟩,
    fun {f} hf hz => ?_⟩
  rw [add_mul,Finset.sum_mul,Finset.sum_mul]
  refine ⟨le_trans ?_ le_self_add,le_trans ?_ le_add_self⟩
  · refine Finset.sum_le_sum fun a _ => ?_
    unfold L
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_right (pow_le_pow_left₀ zero_le (hb a hf hz).1 _) _
  · refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ zero_le (hb a hf hz).2 _

end Curvature.Graph.Heights.Compact
