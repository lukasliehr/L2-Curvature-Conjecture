import Curvature.Wave.Background.Interval

/-!
# Uniform convergence of curves and their derivatives

Lemma 18.19 (`st:fe020-3:derivative-limit`). The increment identity
passes to the limit by the supremum bound on each closed prefix.
The primitive has the asserted within-derivative at both endpoints.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : ℝ} {w : ℕ → ℝ → Y} {f v : ℝ → Y}

omit [CompleteSpace Y] in
private theorem prefix_limit (hc : ∀ n, ContinuousOn (w n) (Icc 0 T))
    (h : TendstoUniformlyOn w f atTop (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, w n s) atTop (𝓝 (∫ s in (0:ℝ)..t, f s)) := by
  have hf := h.continuousOn (Eventually.of_forall hc).frequently
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (|t-0| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with n hn
  rw [dist_comm,dist_eq_norm,← intervalIntegral.integral_sub
    ((hf.mono hs).intervalIntegrable_of_Icc ht.1) (((hc n).mono hs).intervalIntegrable_of_Icc ht.1)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) ?_).trans_lt ?_
  · rw [uIoc_of_le ht.1]
    intro x hx
    rw [← dist_eq_norm]
    exact (hn x (hs (Ioc_subset_Icc_self hx))).le
  · exact (mul_lt_mul_of_pos_left (lt_add_one _) hδ).trans_eq
      (div_mul_cancel₀ ε (by positivity))

theorem derivative_limit (hT : 0 < T)
    (hw : ∀ n, ContDiffOn ℝ 1 (w n) (Icc 0 T))
    (hwlim : TendstoUniformlyOn w f atTop (Icc 0 T))
    (hvlim : TendstoUniformlyOn (fun n => derivWithin (w n) (Icc 0 T)) v atTop (Icc 0 T)) :
    ContDiffOn ℝ 1 f (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt f (v t) (Icc 0 T) t := by
  have hc (n : ℕ) := (hw n).continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hv := hvlim.continuousOn (Eventually.of_forall hc).frequently
  have he : EqOn f (fun t => f 0 + ∫ s in (0:ℝ)..t, v s) (Icc 0 T) := by
    intro t ht
    have hu := (hwlim.tendsto_at (left_mem_Icc.mpr hT.le)).add (prefix_limit hc hvlim ht)
    exact tendsto_nhds_unique (hwlim.tendsto_at ht)
      (hu.congr' (Eventually.of_forall fun n => (curve_increment hT (hw n) ht).symm))
  obtain ⟨hp,hd⟩ := continuous_primitive hT hv
  exact ⟨(contDiffOn_const.add hp).congr he,
    fun t ht => ((hd t ht).const_add (f 0)).congr (fun _ hs => he hs) (he ht)⟩

end Curvature.Wave
