import Curvature.Wave.DerivativeLimit

/-!
# Uniform convergence tools for the Euclidean equation

The cutoff error has a bound C/N. After differencing fields the
bound is a sum of two such terms. These estimates are uniform on the
given set and require no bounds on the chosen extensions off it.

See `st:a3-linear-wave:euclidean`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Wave.Convergence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set ℝ} {u : ℕ → ℝ → E} {U : ℝ → E} {K : ℝ}

theorem inv_rate (K : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * K) atTop (𝓝 0) := by
  simpa only [zero_mul,Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const K

omit [NormedSpace ℝ E] in
theorem uniform_zero (h : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ D, ‖u n t‖ ≤ (n:ℝ)⁻¹ * K) :
    TendstoUniformlyOn u 0 atTop D := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 1,(inv_rate K).eventually (gt_mem_nhds hε)] with n hn h₀
  intro t ht
  rw [Pi.zero_apply,dist_zero_left]
  exact (h n hn t ht).trans_lt h₀

omit [NormedSpace ℝ E] in
theorem uniform_cauchy
    (h : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m → ∀ t ∈ D,
      ‖u n t - u m t‖ ≤ (n:ℝ)⁻¹ * K + (m:ℝ)⁻¹ * K) :
    UniformCauchySeqOn u atTop D := by
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and ((inv_rate K).eventually (gt_mem_nhds (half_pos hε))))
  refine ⟨N,fun n hn m hm t ht => ?_⟩
  rw [dist_eq_norm]
  exact (h n (hN n hn).1 m (hN m hm).1 t ht).trans_lt
    (add_halves ε ▸ add_lt_add (hN n hn).2 (hN m hm).2)

omit [NormedSpace ℝ E] in
theorem limit [CompleteSpace E] (hc : UniformCauchySeqOn u atTop D) :
    ∃ U, TendstoUniformlyOn u U atTop D := by
  classical
  have he (t : ℝ) : ∃ v, t ∈ D → Tendsto (fun n => u n t) atTop (𝓝 v) := by
    by_cases ht : t ∈ D
    · obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq ht)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose v hv using he
  exact ⟨v,hc.tendstoUniformlyOn_of_tendsto hv⟩

omit [NormedSpace ℝ E] in
theorem uniform_const (D : Set ℝ) (f : ℝ → E) :
    TendstoUniformlyOn (fun _ : ℕ => f) f atTop D := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => .of_forall fun _ _ _ => ?_
  rwa [dist_self]

theorem uniform_apply {A : ℝ → E →L[ℝ] F} (hK : 0 ≤ K) (hA : ∀ t ∈ D, ‖A t‖ ≤ K)
    (hu : TendstoUniformlyOn u U atTop D) :
    TendstoUniformlyOn (fun n t => A t (u n t)) (fun t => A t (U t)) atTop D := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hp : 0 < K + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / (K + 1)) (div_pos hε hp)] with n hn
  intro t ht
  have h₀ := hn t ht
  rw [dist_eq_norm] at h₀
  rw [dist_eq_norm,← map_sub]
  exact ((A t).le_of_opNorm_le ((hA t ht).trans (le_add_of_nonneg_right zero_le_one)) _).trans_lt
    ((lt_div_iff₀' hp).mp h₀)

theorem common_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℕ → ℝ → F} {V : ℝ → F} (L : E →L[ℝ] F)
    (hu : TendstoUniformlyOn u U atTop D) (hv : TendstoUniformlyOn v V atTop D)
    (he : ∀ n t, t ∈ D → L (u n t) = v n t) {t : ℝ} (ht : t ∈ D) :
    L (U t) = V t :=
  tendsto_nhds_unique ((L.continuous.continuousAt.tendsto.comp
    (hu.tendsto_at ht)).congr (fun n => he n t ht)) (hv.tendsto_at ht)

omit [NormedSpace ℝ E] in
theorem difference_integral {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (ha : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ a) (hb : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ b) :
    (∫ t in (0:ℝ)..T, ‖f t - g t‖) ≤ T * (a+b) := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hT
    ((hf.sub hg).norm.intervalIntegrable_of_Icc hT)
    ((continuousOn_const (c := a+b)).intervalIntegrable_of_Icc hT)
    (fun t ht => (norm_sub_le _ _).trans (add_le_add (ha t ht) (hb t ht)))
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,Pi.sub_apply] using h

end Curvature.Wave.Convergence
