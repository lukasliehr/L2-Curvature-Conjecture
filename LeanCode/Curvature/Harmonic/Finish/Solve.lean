import Curvature.Harmonic.Finish.Energy
import Curvature.Harmonic.Finish.Flux
import Curvature.Harmonic.Finish.MetricError
import Curvature.Harmonic.Finish.Chart
import Curvature.Harmonic.MetricChange

/-!
# Small harmonic coordinate corrections on a common tail

For `st:fd019-3:finish-chart`, choose the density and product constants
once. The smooth energy solutions are selected independently at each
index. All three gradients tend to zero in the ordered whole-space H²
norm. The inverse and metric estimates then hold on a single tail.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish
open Extension.Ball.Density
open RicciCoordinates (Mat)
open MetricChange (Data error errorSize changed targetSize)

variable {G : ℕ → X → Mat 3}

private theorem half_tendsto {a : ℕ → ℝ≥0∞} (h : Tendsto a atTop (𝓝 0)) :
    ∀ᶠ n in atTop, a n ≤ ENNReal.ofReal (1/2) :=
  h.eventually_le_const (by positivity)

private theorem constant_times {a : ℕ → ℝ≥0∞} (h : Tendsto a atTop (𝓝 0)) (A : ℝ) :
    Tendsto (fun n => ENNReal.ofReal A * a n) atTop (𝓝 0) := by
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A)
    h (.inr ENNReal.ofReal_ne_top)

/-- The small perturbation of the coefficient is estimated independently
of every higher derivative of the individual metrics. -/
theorem solve_columns (hs : ∀ n, ContDiffOn ℝ ∞ (G n) (ball 0 4))
    (hG : ∀ n, ∀ x ∈ ball 0 4, (G n x).IsSymm)
    (ht : Tendsto (fun n => beta (G n)) atTop (𝓝 0)) :
    ∃ u : ℕ → Fin 3 → X → ℝ, (∀ n i, ContDiff ℝ ∞ (u n i)) ∧
      (∀ i, Tendsto (fun n => h2 univ (D₁ (u n i))) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, HarmonicOnThree (G n) (corrected (u n)) := by
  obtain ⟨A,_,hA⟩ := coefficient
  obtain ⟨C,_,hC⟩ := column_estimate
  let d (n : ℕ) := ENNReal.ofReal A * beta (G n)
  have hd : Tendsto d atTop (𝓝 0) := constant_times ht A
  have hex : ∀ᶠ n in atTop, ∃ v : Fin 3 → X → ℝ, (∀ i, ContDiff ℝ ∞ (v i)) ∧
      (∀ i, h2 univ (D₁ (v i)) ≤ 2 * d n) ∧ HarmonicOnThree (G n) (corrected v) := by
    filter_upwards [ht.eventually_le_const (by positivity : (0:ℝ≥0∞) < ENNReal.ofReal (1/4)),
      half_tendsto hd,half_tendsto (constant_times hd C)] with n hn hn' hn''
    obtain ⟨_,q,hq,hsq,hk,_,he,hb⟩ := hA (hs n) (hG n) hn
    have hP : h2 univ (q-1) ≤ d n := (le_add_right (le_add_left le_rfl)).trans hb
    have hq' : ∀ x, ‖q x - 1‖ ≤ 1/2 := by
      have hb' : eLpNorm (q-1) ⊤ (volume.restrict (univ : Set X)) ≤ ENNReal.ofReal (1/2) := by
        rw [Measure.restrict_univ]
        exact ((le_add_right (le_add_right le_rfl)).trans hb).trans hn'
      exact fun x => continuous_bound isOpen_univ
        (hq.continuous.sub continuous_const).continuousOn (by norm_num) hb' (mem_univ x)
    have step (i : Fin 3) : ∃ v : X → ℝ, ContDiff ℝ ∞ v ∧ Column q i v ∧
        h2 univ (D₁ v) ≤ 2 * d n := by
      obtain ⟨v,hv,hdiv,hw⟩ := energy_column hq hsq hq' hk i
      dsimp only at hw
      have hv₂ : h2 univ (D₁ v) < ⊤ := h2_finite (Ω := ⊤) (f := D₁ v) hw.1
      have hsmall : ENNReal.ofReal C * h2 univ (q-1) ≤ ENNReal.ofReal (1/2) :=
        (mul_le_mul_right hP _).trans hn''
      have hle := hC (q-1) v i (hq.sub contDiff_const) hk hv hv₂ hw.2.2.1 hsmall
      exact ⟨v,hv,hdiv,hle.trans (mul_le_mul_right hP _)⟩
    choose v hv hdiv hv' using step
    exact ⟨v,hv,hv',harmonic_flux he hv hdiv⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hex
  have hall (n : ℕ) : ∃ v : Fin 3 → X → ℝ, (∀ i, ContDiff ℝ ∞ (v i)) ∧
      (N ≤ n → (∀ i, h2 univ (D₁ (v i)) ≤ 2 * d n) ∧ HarmonicOnThree (G n) (corrected v)) := by
    by_cases hn : N ≤ n
    · obtain ⟨v,hv,hh⟩ := hN n hn
      exact ⟨v,hv,fun _ => hh⟩
    · exact ⟨fun _ _ => 0,fun _ => contDiff_const,fun h => (hn h).elim⟩
  choose u hu h using hall
  refine ⟨u,hu,fun i => ?_,(eventually_ge_atTop N).mono fun n hn => (h n hn).2⟩
  have ht' := ENNReal.Tendsto.const_mul (a := 2) hd (.inr (by simp))
  rw [mul_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (.of_forall fun _ => zero_le) ((eventually_ge_atTop N).mono fun n hn => (h n hn).1 i)

/-- The metric-change bound applies to every further open restriction
of this same inverse. The source of that restriction can depend on n. -/
theorem solve (hs : ∀ n, ContDiffOn ℝ ∞ (G n) (ball 0 4))
    (hG : ∀ n, ∀ x ∈ ball 0 4, (G n x).IsSymm)
    (ht : Tendsto (fun n => beta (G n)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ (Y : X → X) (ψ : OpenPartialHomeomorph X X),
      ContDiff ℝ ∞ Y ∧ Y 0 = 0 ∧ HarmonicOnThree (G n) Y ∧
      ψ.source = ball 0 3 ∧ EqOn Y ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ χ : OpenPartialHomeomorph X X, χ.source ⊆ ball 0 3 → EqOn Y χ χ.source →
        ContDiffOn ℝ ∞ χ.symm χ.target →
        targetSize χ.target (changed (G n) χ.symm - 1) ≤ ENNReal.ofReal δ := by
  obtain ⟨u,hu,hU,hdiv⟩ := solve_columns hs hG ht
  have hi := corrected_inverse hu hU
  obtain ⟨hd,he⟩ := metric_control hs ht (fun n => corrected_smooth (hu n))
    (corrected_tendsto hu hU) (hi.mono fun _ h => h.1)
  obtain ⟨C,_,hc⟩ := MetricChange.metric_change (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (1:ℝ) ≤ 4)
  filter_upwards [hi,hd,hdiv,(constant_times he C).eventually_le_const (ENNReal.ofReal_pos.mpr hδ),
    he.eventually (gt_mem_nhds (by simp : (0:ℝ≥0∞) < ⊤))] with n hn hD hf hb hm
  obtain ⟨ψ,hψ,hψ',hψ''⟩ := hn.2
  exact ⟨_,ψ,corrected_smooth (hu n),corrected_zero _,hf,hψ,hψ',hψ'',
    fun χ hχ heq hχ' => (hc hD (subset_refl _) χ hχ heq hχ' hm).trans hb⟩

end Curvature.Harmonic.Finish
