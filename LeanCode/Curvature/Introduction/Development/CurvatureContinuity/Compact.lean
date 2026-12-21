import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Continuity of a norm from common compact approximations

For `st:fd208-1:curvature-continuity`, the compact integral is
continuous by dominated convergence. The comparison of full and
compact L² norms then uses one tail in each direction.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Development.CurvatureContinuity

variable {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsLocallyFiniteMeasure μ] {K : Set Y}

private theorem compact_two {f : Y → ℝ} (hf : Continuous f) (hK : IsCompact K) :
    MemLp f 2 (μ.restrict K) := by
  letI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem hK.measurableSet).mono fun y hy => hC y hy)

theorem compact_comparison {f : Y → ℝ} (hf : Continuous f) (hK : IsCompact K)
    {δ : ℝ} (hd : 0 ≤ δ) (ht : eLpNorm f 2 (μ.restrict Kᶜ) ≤ ENNReal.ofReal δ) :
    eLpNorm f 2 μ < ⊤ ∧
    (eLpNorm f 2 (μ.restrict K)).toReal ≤ (eLpNorm f 2 μ).toReal ∧
    (eLpNorm f 2 μ).toReal ≤ (eLpNorm f 2 (μ.restrict K)).toReal + δ := by
  have hm := hK.measurableSet
  have hh := (compact_two (μ := μ) hf hK).2
  have hb : eLpNorm f 2 μ ≤ eLpNorm f 2 (μ.restrict K) + ENNReal.ofReal δ := by
    have he : K.indicator f + Kᶜ.indicator f = f := by
      funext y
      by_cases hy : y ∈ K <;> simp [hy]
    have h := eLpNorm_add_le ((hf.aestronglyMeasurable (μ := μ)).indicator hm)
      (hf.aestronglyMeasurable.indicator hm.compl) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hm,
      eLpNorm_indicator_eq_eLpNorm_restrict hm.compl] at h
    exact h.trans (add_le_add le_rfl ht)
  have hn := ENNReal.add_lt_top.mpr ⟨hh, ENNReal.ofReal_lt_top (r := δ)⟩
  have hfin := hb.trans_lt hn
  refine ⟨hfin, ENNReal.toReal_mono hfin.ne (eLpNorm_mono_measure _ Measure.restrict_le_self), ?_⟩
  have h := ENNReal.toReal_mono hn.ne hb
  rwa [ENNReal.toReal_add hh.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd] at h

variable {f : X → Y → ℝ} {a : X} {B : Set X}

theorem continuous_compact_norm (μ : Measure Y) [IsLocallyFiniteMeasure μ]
    (hf : Continuous (Function.uncurry f)) (hK : IsCompact K)
    (hc : IsCompact B) (hn : B ∈ 𝓝 a) :
    ContinuousAt (fun s => (eLpNorm (f s) 2 (μ.restrict K)).toReal) a := by
  let F : X → Y → ℝ := fun s y => ‖f s y‖ ^ 2
  have hF : Continuous (Function.uncurry F) := hf.norm.pow 2
  obtain ⟨C,hC⟩ := (hc.prod hK).exists_bound_of_continuousOn hF.continuousOn
  have hi : ContinuousAt (fun s => ∫ y in K, F s y ∂μ) a := by
    apply continuousAt_of_dominated (bound := fun _ => C)
    · exact .of_forall fun s =>
        (hF.comp ((continuous_const (y := s)).prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [hn] with s hs
      exact (ae_restrict_mem hK.measurableSet).mono fun y hy => hC (s,y) ⟨hs,hy⟩
    · exact integrableOn_const hK.measure_ne_top
    · exact ae_of_all _ fun y =>
        (hF.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousAt
  have he (s : X) : (eLpNorm (f s) 2 (μ.restrict K)).toReal = √(∫ y in K, F s y ∂μ) := by
    have hs : Continuous (f s) := hf.comp ((continuous_const (y := s)).prodMk continuous_id)
    rw [(compact_two (μ := μ) hs hK).eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness),
      ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
    simp_rw [Real.rpow_two]
    exact ENNReal.toReal_ofReal (by positivity)
  simp_rw [he]
  exact hi.sqrt

theorem continuous_of_uniform_tails (hf : Continuous (Function.uncurry f))
    (hc : IsCompact B) (hn : B ∈ 𝓝 a)
    (ht : ∀ δ : ℝ, 0 < δ → ∃ K : Set Y, IsCompact K ∧
      ∀ s ∈ B, eLpNorm (f s) 2 (μ.restrict Kᶜ) ≤ ENNReal.ofReal δ) :
    ContinuousAt (fun s => (eLpNorm (f s) 2 μ).toReal) a := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨K, hK, hb⟩ := ht (ε/2) (by positivity)
  have hi := continuous_compact_norm μ hf hK hc hn
  have he (s : X) (hs : s ∈ B) := (compact_comparison
    (show Continuous (f s) from hf.comp ((continuous_const (y := s)).prodMk continuous_id))
    hK (show 0 ≤ ε/2 by positivity) (hb s hs)).2
  filter_upwards [hn, Metric.continuousAt_iff'.mp hi (ε/2) (by positivity)] with s hs hd
  rw [Real.dist_eq, abs_lt] at hd ⊢
  obtain ⟨h₁,h₂⟩ := he a (mem_of_mem_nhds hn)
  obtain ⟨h₃,h₄⟩ := he s hs
  constructor <;> linarith

end Curvature.Development.CurvatureContinuity
