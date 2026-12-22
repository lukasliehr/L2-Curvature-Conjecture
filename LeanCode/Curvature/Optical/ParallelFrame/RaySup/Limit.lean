import Curvature.Optical.ParallelFrame.RaySup.Localization

/-!
# Removing the ray and spatial regularizations

For `st:fm096-1:ray-sup` apply Fatou to the fourth powers of
the scalar maxima. It suffices to pass to the limit at each
fixed time before taking its supremum.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X time slab xt)

variable {s A δ : ℝ} {f a g : Field}

theorem fatou {u : ℕ → Field} (hs : 0 < s) (hf : ContinuousOn f (strip s))
    (hu : ∀ n, ContinuousOn (u n) (strip s))
    (he : ∀ z ∈ strip s, Tendsto (fun n => u n z) atTop (𝓝 (f z)))
    {B : ℕ → ℝ} {b : ℝ} (hb : Tendsto B atTop (𝓝 b))
    (h : ∀ n, xt s 4 ⊤ (u n) ≤ ENNReal.ofReal (B n)) :
    xt s 4 ⊤ f ≤ ENNReal.ofReal b := by
  have hn : (4:ℕ) ≠ 0 := by decide
  have hi (n) : (∫⁻ x, maximum s (u n) x ^ 4) ≤ ENNReal.ofReal (B n) ^ 4 := by
    have hh := pow_le_pow_left' (h n) 4
    rw [xt_eq hs (hu n),fourth_norm] at hh
    simpa only [enorm_eq_self] using hh
  have hm (n) := (maximum_measurable hs (hu n)).pow_const (4:ℕ)
  rw [← ENNReal.pow_le_pow_left_iff hn,xt_eq hs hf,fourth_norm]
  refine (lintegral_mono ?_).trans ((lintegral_liminf_le hm).trans
    ((liminf_le_liminf (.of_forall hi)).trans_eq ((ENNReal.continuous_pow 4).continuousAt.tendsto.comp (ENNReal.tendsto_ofReal hb)).liminf_eq))
  intro x
  simp only [enorm_eq_self]
  conv_lhs => simp only [maximum,ENNReal.iSup_pow_of_ne_zero hn]
  refine iSup₂_le fun t ht => ?_
  have h₀ := ((ENNReal.continuous_pow 4).continuousAt.tendsto.comp (he (t,x) ⟨ht,mem_univ _⟩).enorm).liminf_eq
  exact h₀.symm.trans_le (liminf_le_liminf (.of_forall fun _ =>
    pow_le_pow_left' (maximum_ge ht x _) 4))

namespace Control

variable (d : Control s A f g a)
include d

theorem error_continuous (c : Cutoff) (δ : ℝ) :
    ContinuousOn (error A a f c δ) (strip s) :=
  (d.space.const_mul _).add (d.continuous.const_mul _)

theorem error_size (c : Cutoff) (hδ : 0 < δ) {S F : ℝ}
    (hS : 0 ≤ S) (hF : 0 ≤ F)
    (ha : eLpNorm a 2 (slab s) ≤ ENNReal.ofReal S)
    (hf : eLpNorm f 2 (slab s) ≤ ENNReal.ofReal F) :
    eLpNorm (error A a f c δ) 2 (slab s) ≤ ENNReal.ofReal (√A*S + δ*c.B*F) := by
  have hp := c.B_nonneg
  have he : error A a f c δ = √A • a + (δ*c.B) • f := rfl
  rw [he,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity : 0 ≤ δ*c.B)]
  refine (eLpNorm_add_le ((measurable d.space).const_smul _)
    ((measurable d.continuous).const_smul _) (by norm_num)).trans ?_
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg (by positivity : 0 ≤ √A),
    Real.enorm_of_nonneg (by positivity : 0 ≤ δ*c.B)]
  exact add_le_add (mul_le_mul_right ha _) (mul_le_mul_right hf _)

theorem bounded {I G S F : ℝ} (hi : 0 ≤ I) (hg : 0 ≤ G) (ha : 0 ≤ S) (hf : 0 ≤ F)
    (hI : eLpNorm (initial f) 4 volume ≤ ENNReal.ofReal I)
    (hG : eLpNorm g 2 (slab s) ≤ ENNReal.ofReal G)
    (hS : eLpNorm a 2 (slab s) ≤ ENNReal.ofReal S)
    (hF : eLpNorm f 2 (slab s) ≤ ENNReal.ofReal F) :
    xt s 4 ⊤ f ≤ ENNReal.ofReal (estimate I (√A*S) G) := by
  let c := cutoff_exists.some
  let ε (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have he (n) : 0 < ε n := by unfold ε; positivity
  let B (n) := estimate I (√A*S + ε n*c.B*F) G
  have hB : Tendsto B atTop (𝓝 (estimate I (√A*S) G)) := by
    have hl : Continuous (fun t => estimate I (√A*S + t*c.B*F) G) := by
      unfold estimate
      fun_prop
    simpa only [zero_mul,add_zero] using! hl.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine fatou (u := fun n => c.test f (ε n)) d.duration d.continuous
    (fun n => (d.smooth_test c (he n)).continuousOn)
    (fun _ hz => c.limit (d.length _ hz)) hB ?_
  intro n
  have hp := c.B_nonneg
  have hp' := he n
  refine compact d.duration (d.smooth_test c hp') (fun _ hz => (d.test_range c hp' hz).1)
    (isCompact_closedBall (0:X) (2/ε n)) (fun t _ _ hx => c.off f hp' t hx)
    d.derivative (d.time_test c hp') (d.error_continuous c _) (d.space_test c hp')
    hi (by positivity) hg ?_ (d.error_size c hp' ha hf hS hF) hG
  refine (eLpNorm_mono_real ?_).trans hI
  intro x
  have h := d.test_range c hp' (z := (0,x)) ⟨left_mem_Icc.mpr d.duration.le,mem_univ _⟩
  exact (Real.norm_of_nonneg h.1).trans_le h.2

end Control

end Curvature.Optical.RaySup
