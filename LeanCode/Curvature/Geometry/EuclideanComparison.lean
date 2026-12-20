import Curvature.Geometry.Distance

/-!
# Comparison of Riemannian and Euclidean distance

Part 13, Lemma 87.1 (`st:fm132-1:metric-comparison`). The lower bound
is proved on each piece of the original admissible path, retaining the
one-sided derivatives through the endpoints for integration. The upper
bound uses a single straight path. Completeness refers to the uniform
structure of the resulting length metric.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal Manifold ContDiff Topology

namespace Curvature.IsRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : BilinearField 𝓘(ℝ, E) E} (hg : IsRiemannian 𝓘(ℝ, E) g)
    {a A : ℝ} {x y : E}

/-- In a global Euclidean chart the tangent coordinate is the ordinary derivative. -/
theorem speed_eq_deriv (γ : ℝ → E) (t : ℝ) :
    hg.speed γ t = Real.sqrt (g (γ t) (show E from deriv γ t) (show E from deriv γ t)) := by
  rw [hg.speed_eq, mfderiv_eq_fderiv]
  rfl

theorem norm_le_piece_length (ha : 0 < a) (hlo : ∀ x w : E, a * ‖w‖ ^ 2 ≤ g x w w)
    {s t : ℝ} (hst : s < t) {γ : ℝ → E}
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc s t)) :
    ENNReal.ofReal (Real.sqrt a * ‖γ t - γ s‖) ≤ hg.elength γ s t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let v := derivWithin γ (Icc s t)
  have hc : ContinuousOn v (Icc s t) :=
    hγ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl
  have hi : IntegrableOn v (Icc s t) := hc.integrableOn_compact isCompact_Icc
  have hs := hg.integrableOn_speed hst.le hγ
  have he (r : ℝ) (hr : r ∈ Ioo s t) : v r = deriv γ r :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
  have hder (r : ℝ) (hr : r ∈ Ioo s t) : HasDerivWithinAt γ (v r) (Ioi r) r := by
    rw [he r hr]
    exact ((hγ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hr.1 hr.2)).hasDerivAt.hasDerivWithinAt
  have hft := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst.le hγ.continuousOn
    hder ((intervalIntegrable_iff_integrableOn_Icc_of_le hst.le).mpr hi)
  rw [intervalIntegral.integral_of_le hst.le, integral_Icc_eq_integral_Ioc.symm] at hft
  rw [← hft, hg.elength_of_integrable hs]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.sqrt_nonneg a)).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (hi.norm.const_mul _) hs
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [hg.speed_eq_deriv, he r hr]
  simpa only [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _)] using
    Real.sqrt_le_sqrt (hlo (γ r) (deriv γ r))

/-- The lower estimate holds for every admissible finite subdivision. -/
theorem norm_le_admissible_length (ha : 0 < a)
    (hlo : ∀ x w : E, a * ‖w‖ ^ 2 ≤ g x w w) (P : Admissible E x y) :
    Real.sqrt a * ‖x - y‖ ≤ hg.length P := by
  have h (i : ℕ) (hi : i ≤ P.n) : 0 ≤ P.cut i ∧
      ENNReal.ofReal (Real.sqrt a * ‖P.curve (P.cut i) - x‖) ≤
        hg.elength P.curve 0 (P.cut i) := by
    induction i with
    | zero => simp [P.first, P.start]
    | succ i ih =>
      obtain ⟨h0, hh⟩ := ih (Nat.le_of_succ_le hi)
      have hs := P.step i hi
      refine ⟨h0.trans hs.le, ?_⟩
      rw [← hg.elength_add _ h0 hs.le]
      have ht := norm_sub_le_norm_sub_add_norm_sub
        (P.curve (P.cut (i+1))) (P.curve (P.cut i)) x
      refine le_trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg a))) ?_
      rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity), add_comm]
      exact add_le_add hh (hg.norm_le_piece_length ha hlo hs (P.smooth i hi))
  have he := (h P.n le_rfl).2
  rw [P.last, P.finish, norm_sub_rev, hg.elength_eq_length P] at he
  exact (ENNReal.ofReal_le_ofReal_iff (hg.length_nonneg P)).mp he

theorem dist_lower (ha : 0 < a) (hlo : ∀ x w : E, a * ‖w‖ ^ 2 ≤ g x w w) (x y : E) :
    Real.sqrt a * ‖x-y‖ ≤ hg.dist x y := by
  letI := hg.admissible_nonempty x y
  rw [hg.dist_eq_iInf_length]
  exact le_ciInf (hg.norm_le_admissible_length ha hlo)

/-- This argument also applies when the segment degenerates to a point. -/
theorem dist_upper (hA : 0 ≤ A) (hhi : ∀ x w : E, g x w w ≤ A * ‖w‖ ^ 2) (x y : E) :
    hg.dist x y ≤ Real.sqrt A * ‖x-y‖ := by
  let γ := fun t : ℝ ↦ x + t • (y-x)
  have hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) :=
    ContDiffOn.contMDiffOn (by unfold γ; fun_prop)
  have hd (t) : deriv γ t = y-x := by
    have hu : HasDerivAt γ (y-x) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    exact hu.deriv
  let P := Admissible.single (γ := γ) (x := x) (y := y) (by simp [γ]) (by simp [γ]) hγ
  refine (hg.dist_le_length P).trans ?_
  rw [hg.length_eq]
  change (∫ t in Icc (0:ℝ) 1, hg.speed γ t) ≤ _
  calc
    _ ≤ ∫ _t in Icc (0:ℝ) 1, Real.sqrt A * ‖x-y‖ := by
      refine setIntegral_mono_on (hg.integrableOn_speed zero_le_one hγ)
        (continuousOn_const.integrableOn_compact isCompact_Icc) measurableSet_Icc ?_
      intro t _
      rw [hg.speed_eq_deriv, hd, norm_sub_rev]
      simpa only [Real.sqrt_mul hA, Real.sqrt_sq (norm_nonneg _)] using
        Real.sqrt_le_sqrt (hhi (γ t) (y-x))
    _ = _ := by simp [Real.volume_real_Icc]

theorem sequentiallyComplete_of_lower (ha : 0 < a)
    (hlo : ∀ x w : E, a * ‖w‖ ^ 2 ≤ g x w w) : hg.SequentiallyComplete := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro u hu
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hp := Real.sqrt_pos.mpr ha
  obtain ⟨N, hN⟩ := hu (Real.sqrt a * ε) (mul_pos hp hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact (mul_lt_mul_iff_right₀ hp).mp
    ((hg.dist_lower ha hlo (u m) (u n)).trans_lt (hN m hm n hn))

theorem metric_comparison (ha : 0 < a) (hA : a ≤ A)
    (h : ∀ x w : E, a * ‖w‖ ^ 2 ≤ g x w w ∧ g x w w ≤ A * ‖w‖ ^ 2) :
    (∀ x y : E, Real.sqrt a * ‖x-y‖ ≤ hg.dist x y ∧
      hg.dist x y ≤ Real.sqrt A * ‖x-y‖) ∧
    hg.SequentiallyComplete ∧ @CompleteSpace E hg.metric.toUniformSpace := by
  have hlo := fun x w ↦ (h x w).1
  have hs := hg.sequentiallyComplete_of_lower ha hlo
  refine ⟨fun x y ↦ ⟨hg.dist_lower ha hlo x y,
    hg.dist_upper (ha.le.trans hA) (fun z w ↦ (h z w).2) x y⟩, hs, ?_⟩
  letI : MetricSpace E := hg.metric
  exact @Metric.complete_of_cauchySeq_tendsto E hg.metric.toPseudoMetricSpace fun u hu ↦
    hs u ((@Metric.cauchySeq_iff E ℕ hg.metric.toPseudoMetricSpace _ _ u).mp hu)

end Curvature.IsRiemannian
