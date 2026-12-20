import Curvature.Measure.Mollifier.Weak

/-!
# An integrable first weak derivative has zero integral

Part 1, Lemma 4.20 (`st:fourier:balls-density`), part (a). The same
cutoff is rescaled on both sides of the weak equation. The derivative
side has one additional scale factor tending to zero.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology ContDiff

namespace Curvature.Sobolev

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V → E} {v : V}

private theorem tendsto_test_integral (φ : 𝓓((⊤ : Opens V), ℝ)) (hf : Integrable f) :
    Tendsto (fun t : ℝ ↦ ∫ x, φ (t • x) • f x) (𝓝[>] 0) (𝓝 (φ 0 • ∫ x, f x)) := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  rw [← integral_smul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ C * ‖f x‖)
    (.of_forall fun t ↦ ?_) (.of_forall fun t ↦ .of_forall fun x ↦ ?_)
    (hf.norm.const_mul C) (.of_forall fun x ↦ ?_)
  · exact (φ.continuous.comp (continuous_const.smul continuous_id)).aestronglyMeasurable.smul hf.1
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · have hc : Continuous (fun t : ℝ ↦ φ (t • x) • f x) :=
      (φ.continuous.comp (continuous_id.smul continuous_const)).smul continuous_const
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ))).tendsto

theorem HasWeakDeriv.integral_eq_zero (h : HasWeakDeriv volume ⊤ [v] f g)
    (hf : Integrable f) (hg : Integrable g) : (∫ x, g x) = 0 := by
  let χ := cutoffTest V
  have hc : χ 0 = 1 := cutoff_one (by simp)
  have hl := tendsto_test_integral χ hg
  rw [hc, one_smul] at hl
  have htend : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr := (htend.smul
    (tendsto_test_integral (testD [v] χ) hf)).neg
  rw [zero_smul, neg_zero] at hr
  apply tendsto_nhds_unique hl
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  let φ : 𝓓((⊤ : Opens V), ℝ) :=
    ⟨fun x ↦ χ (t • x), χ.contDiff.comp (contDiff_const.smul contDiff_id),
      χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero t ht'.ne'), subset_univ _⟩
  have he : (testD [v] φ : V → ℝ) = fun x ↦ t * testD [v] χ (t • x) := by
    rw [← directional_testD, ← directional_testD]
    simpa only [zero_add, List.length_singleton, pow_one] using!
      directional_affine χ.contDiff [v] 0 t
  have hw := h.equation φ
  simp_rw [he, mul_smul] at hw
  rw [integral_smul, List.length_singleton, pow_one, neg_one_smul] at hw
  exact hw.symm

end Curvature.Sobolev
