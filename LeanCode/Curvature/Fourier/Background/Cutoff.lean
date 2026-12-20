import Curvature.Fourier.Background.Transforms
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# One Schwartz approximant for all sufficiently late cutoffs

Remark 4.3 (`st:fourier:background`), item (10). The proof only needs
continuous scalar cutoffs with the stated range and pointwise limit.
The Schwartz map is chosen once, before the cutoff index.
-/

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace Curvature.Fourier

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {η : ℕ → V → ℝ}

theorem cutoff_schwartz_tendsto (hfin : p < ∞) (hη : ∀ n, Continuous (η n))
    (hr : ∀ n x, η n x ∈ Icc (0 : ℝ) 1) (ht : ∀ x, Tendsto (fun n => η n x) atTop (𝓝 1))
    (φ : 𝓢(V, E)) :
    Tendsto (fun n => eLpNorm ((fun x => η n x • φ x) - ⇑φ) p volume) atTop (𝓝 0) := by
  let d (n : ℕ) (x : V) := η n x • φ x - φ x
  let f (n : ℕ) (x : V) := ‖d n x‖ₑ ^ p.toReal
  let g (x : V) := ‖φ x‖ₑ ^ p.toReal
  have hp₀ := (zero_lt_one.trans_le hp.out).ne'
  have hpos := ENNReal.toReal_pos hp₀ hfin.ne
  have hm (n) : Measurable (f n) :=
    (((hη n).smul φ.continuous).sub φ.continuous).enorm.measurable.pow_const _
  have hb (n) : f n ≤ᵐ[volume] g := by
    refine .of_forall fun x => ENNReal.rpow_le_rpow ?_ hpos.le
    have h : ‖d n x‖ ≤ ‖φ x‖ := by
      change ‖η n x • φ x - φ x‖ ≤ _
      rw [show η n x • φ x - φ x = (η n x - 1) • φ x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
        ⟨by linarith [(hr n x).1], by linarith [(hr n x).2]⟩)
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal h
  have hi : (∫⁻ x, g x) ≠ ∞ :=
    ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hfin.ne).mp (φ.memLp p).2).ne
  have hl : ∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (0 : ℝ≥0∞)) := by
    refine .of_forall fun x => ?_
    have h : Tendsto (fun n => d n x) atTop (𝓝 0) := by
      simpa only [d, one_smul, sub_self] using
        ((ht x).smul (tendsto_const_nhds (x := φ x))).sub (tendsto_const_nhds (x := φ x))
    simpa only [enorm_zero, ENNReal.zero_rpow_of_pos hpos, Function.comp_def, f] using
      (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp h.enorm
  have h := tendsto_lintegral_of_dominated_convergence g hm hb hi (f := fun _ => 0) hl
  simp only [lintegral_zero] at h
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hfin.ne, Pi.sub_apply]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpos), f, d] using
    (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp h

theorem schwartz_cutoff_approximation (hfin : p < ∞) (f : Lp E p (volume : Measure V))
    (hη : ∀ n, Continuous (η n)) (hr : ∀ n x, η n x ∈ Icc (0 : ℝ) 1)
    (ht : ∀ x, Tendsto (fun n => η n x) atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓢(V, E), ∀ᶠ n in atTop, MemLp (fun x => η n x • φ x) p volume ∧
      lpNorm ((fun x => η n x • φ x) - ⇑f) p volume < ε := by
  obtain ⟨φ, hφ⟩ := (schwartz_density p hfin (volume : Measure V) E).exists_dist_lt f hε
  let u (n : ℕ) (x : V) := η n x • φ x
  have hu (n : ℕ) : MemLp (u n) p volume := by
    refine (φ.memLp p).mono ((hη n).smul φ.continuous).aestronglyMeasurable (.of_forall fun x => ?_)
    change ‖η n x • φ x‖ ≤ ‖φ x‖
    rw [norm_smul, Real.norm_of_nonneg (hr n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr n x).2
  have hc := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu φ (φ.memLp p)).mpr
    (cutoff_schwartz_tendsto hfin hη hr ht φ)
  have he : dist ((φ.memLp p).toLp φ) f < ε := by rw [dist_comm]; exact hφ
  refine ⟨φ, ?_⟩
  filter_upwards [(hc.dist (tendsto_const_nhds (x := f))).eventually (gt_mem_nhds he)] with n hn
  refine ⟨hu n, ?_⟩
  change dist ((hu n).toLp _) f < ε at hn
  rw [Lp.dist_def, eLpNorm_congr_ae ((hu n).coeFn_toLp.sub (EventuallyEq.refl _ ⇑f)),
    toReal_eLpNorm ((hu n).1.sub (Lp.memLp f).1)] at hn
  exact hn

end Curvature.Fourier
