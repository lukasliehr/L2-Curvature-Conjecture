import Curvature.Measure.Mollifier.Translation
import Curvature.Measure.Dilation
import Curvature.Fourier.Background.Calculus

/-!
# Continuity of contraction towards a ball center

Part 1, Lemma 4.20 (`st:fourier:balls-density`), part (b). Both the
slope and the input are allowed to vary. Multiplication by the slope
to the m-th power is included to handle derivatives of every order.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal ContDiff Topology Distributions

noncomputable section

namespace Curvature.Sobolev.BallApprox

private theorem triangle {V E : Type*} [MeasurableSpace V] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {f g h : V → E} {μ : Measure V}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ) (hp : 1 ≤ p) :
    eLpNorm (f-h) p μ ≤ eLpNorm (f-g) p μ + eLpNorm (g-h) p μ := by
  simpa only [sub_add_sub_cancel] using eLpNorm_add_le (hf.sub hg) (hg.sub hh) hp

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}
    {f g : V → E} {c : V} {R t : ℝ}

def shrink (c : V) (t : ℝ) (x : V) : V := (1-t) • c + t • x

def pull (c : V) (t : ℝ) (m : ℕ) (f : V → E) : V → E :=
  t ^ m • (f ∘ shrink c t)

theorem shrink_sub_center (c : V) (t : ℝ) (x : V) : shrink c t x - c = t • (x-c) := by
  rw [shrink, sub_smul, one_smul, smul_sub]
  abel

theorem shrink_sub (c : V) (t : ℝ) (x : V) : shrink c t x - x = (1-t) • (c-x) := by
  rw [shrink, smul_sub, sub_smul (1 : ℝ) t x, one_smul]
  abel

theorem continuous_pull (c : V) (t : ℝ) (m : ℕ) (hf : Continuous f) :
    Continuous (pull c t m f) :=
  (hf.comp (continuous_const.add (continuous_const.smul continuous_id))).const_smul _

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private def factor (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : ℝ≥0∞) (m : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ‖t ^ m‖ₑ * ENNReal.ofReal ((t ^ finrank ℝ V)⁻¹) ^ (1 / p).toReal

private theorem factor_tendsto (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : ℝ≥0∞) (m : ℕ) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun n ↦ factor V p m (u n)) atTop (𝓝 1) := by
  have ha : Tendsto (fun n ↦ ‖u n ^ m‖ₑ) atTop (𝓝 1) := by simpa using (hu.pow m).enorm
  have hb : Tendsto (fun n ↦ ENNReal.ofReal ((u n ^ finrank ℝ V)⁻¹) ^ (1 / p).toReal)
      atTop (𝓝 1) := by
    have h := ENNReal.tendsto_ofReal ((hu.pow (finrank ℝ V)).inv₀ (by simp))
    simpa [Function.comp_def] using
      (ENNReal.continuous_rpow_const (y := (1 / p).toReal)).continuousAt.tendsto.comp h
  simpa only [factor, one_mul] using ENNReal.Tendsto.mul ha (.inl one_ne_zero) hb (.inl one_ne_zero)

private theorem norm_pull (c : V) (ht : 0 < t) (p : ℝ≥0∞) (m : ℕ)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (pull c t m f) p volume = factor V p m t * eLpNorm f p volume := by
  have hp := dilation_preserving volume ((1-t) • c) ht
  have hc : ENNReal.ofReal ((t ^ finrank ℝ V)⁻¹) ≠ 0 := by positivity
  change eLpNorm ((t ^ m) • (f ∘ dilationEquiv ((1-t) • c) ht)) p volume = _
  rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving (hf.smul_measure _) hp,
    eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul, factor, mul_assoc]

private theorem pull_test_tendsto (c : V) (R : ℝ) (m : ℕ) (p : ℝ≥0∞)
    (φ : 𝓓(⊤, E)) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun n ↦ eLpNorm (pull c (u n) m φ - ⇑φ) p (volume.restrict (ball c R)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  obtain ⟨D, hD⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (φ.contDiff.continuous_fderiv (by simp))
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let a := fun t : ℝ ↦ ‖t ^ m - 1‖ * C + D * (‖1-t‖ * R)
  have ha : Tendsto (fun n ↦ a (u n)) atTop (𝓝 0) := by
    have hc : Continuous a := by unfold a; fun_prop
    simpa [Function.comp_def, a] using (hc.tendsto 1).comp hu
  let μ : Measure V := volume.restrict (ball c R)
  have hfin : μ univ ^ p.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by
      rw [show μ = _ from rfl, Measure.restrict_apply_univ]
      exact measure_ball_lt_top.ne)
  have ht := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ha) (.inr hfin)
  rw [ENNReal.ofReal_zero, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ ↦ bot_le) (.of_forall fun n ↦ eLpNorm_le_of_ae_bound ?_)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  let y := shrink c (u n) x
  have hd : ‖φ y - φ x‖ ≤ D * ‖y - x‖ :=
    Fourier.segment_increment (fun z _ ↦ φ.contDiff.differentiable (by simp) z)
      (fun z _ ↦ hD z)
  have hy : ‖y-x‖ ≤ ‖1-u n‖ * R := by
    rw [show y = _ from rfl, shrink_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm, norm_sub_rev] using
      (mem_ball.mp hx).le) (norm_nonneg _)
  change ‖u n ^ m • φ y - φ x‖ ≤ _
  rw [show u n ^ m • φ y - φ x = (u n ^ m - 1) • φ y + (φ y - φ x) by
    rw [sub_smul, one_smul]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hd.trans (mul_le_mul_of_nonneg_left hy hD₀)))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

/-- A convergent family of smooth fields may be composed with a family
of contractions tending to the identity. -/
theorem tendsto_pull (hp : 1 ≤ p) (hpt : p < ⊤) (hf : MemLp f p volume)
    (c : V) (R : ℝ) (m : ℕ) {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (ht : Tendsto u atTop (𝓝 1)) {H : ℕ → V → E} (hH : ∀ n, Continuous (H n))
    (hlim : Tendsto (fun n ↦ eLpNorm (H n - f) p volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (pull c (u n) m (H n) - f) p (volume.restrict (ball c R)))
      atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨r, -, hr, hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr₀ := ENNReal.ofReal_pos.mp hr
  obtain ⟨φ, hφ⟩ := exists_test_approximation hp hpt hf (half_pos hr₀)
  let b := eLpNorm (⇑φ - f) p volume
  have hb : b + b < ε := by
    refine lt_of_le_of_lt (add_le_add hφ.le hφ.le) ?_
    rwa [← ENNReal.ofReal_add (half_pos hr₀).le (half_pos hr₀).le, add_halves]
  have hlim' := ENNReal.Tendsto.mul (factor_tendsto V p m ht) (.inl one_ne_zero)
    (hlim.add (tendsto_const_nhds (x := b))) (.inr ENNReal.one_ne_top)
  have ha := hlim'.add ((pull_test_tendsto c R m p φ ht).add (tendsto_const_nhds (x := b)))
  rw [zero_add, one_mul] at ha
  filter_upwards [ha.eventually (gt_mem_nhds hb)] with n hn
  let μ := (volume : Measure V).restrict (ball c R)
  have hi : AEStronglyMeasurable (pull c (u n) m (H n)) μ :=
    (continuous_pull _ _ _ (hH _)).aestronglyMeasurable
  have hj : AEStronglyMeasurable (pull c (u n) m φ) μ :=
    (continuous_pull _ _ _ φ.continuous).aestronglyMeasurable
  have hk : AEStronglyMeasurable (⇑φ) volume := φ.continuous.aestronglyMeasurable
  refine (triangle hi hj hf.1.restrict hp).trans ((add_le_add ?_
    ((triangle hj hk.restrict hf.1.restrict hp).trans
      (add_le_add le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)))).trans hn.le)
  rw [show pull c (u n) m (H n) - pull c (u n) m φ = pull c (u n) m (H n - ⇑φ) by
    ext x; exact (smul_sub _ _ _).symm]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [norm_pull c (hu n) p m ((hH n).aestronglyMeasurable.sub hk)]
  apply mul_le_mul_right
  simpa only [eLpNorm_sub_comm f (⇑φ)] using
    triangle (hH n).aestronglyMeasurable hf.1 hk hp

end Curvature.Sobolev.BallApprox
