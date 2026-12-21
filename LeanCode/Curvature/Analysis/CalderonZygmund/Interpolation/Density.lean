import Curvature.Analysis.CalderonZygmund.Interpolation.Estimate
import Curvature.Measure.Mollifier.Convergence
import Curvature.Measure.Mollifier.Smooth

/-!
# Simultaneous approximation in two Lebesgue norms

Lemma 11.19 (`st:cz-a:interpolation`). Use first the common mollifier
on each bounded truncation and then the original exhaustion. Both
limits preserve the sharp constant by Fatou on the same L² outputs.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology SchwartzMap ContDiff
noncomputable section

namespace Curvature.Elliptic.CZ.Interpolation

variable {p A : ℝ} {T : L2 →L[ℂ] L2}

theorem transfer (hp : 1 ≤ p) {f : X → ℂ} (hf : MemLp f 2 volume)
    (hf' : MemLp f (ENNReal.ofReal p) volume)
    (g : ℕ → X → ℂ) (hg : ∀ n, MemLp (g n) 2 volume)
    (hg' : ∀ n, MemLp (g n) (ENNReal.ofReal p) volume)
    (ht : Tendsto (fun n => eLpNorm (g n - f) 2 volume) atTop (𝓝 0))
    (ht' : Tendsto (fun n => eLpNorm (g n - f) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hb : ∀ n, eLpNorm (T ((hg n).toLp _)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm (g n) (ENNReal.ofReal p) volume) :
    eLpNorm (T (hf.toLp f)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume := by
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hc := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg f hf).mpr ht
  have hd : Tendsto (fun n => eLpNorm (g n) (ENNReal.ofReal p) volume) atTop
      (𝓝 (eLpNorm f (ENNReal.ofReal p) volume)) := by
    simpa only [Lp.enorm_toLp] using ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg' f hf').mpr ht').enorm
  have he := tendstoInMeasure_of_tendsto_Lp (T.continuous.continuousAt.tendsto.comp hc)
  obtain ⟨σ,hσ,hlim⟩ := he.exists_seq_tendsto_ae
  have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) (hd.comp hσ.tendsto_atTop)
    (Or.inr ENNReal.ofReal_ne_top)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun i => (Lp.memLp (T ((hg (σ i)).toLp _))).1)
    _ hlim).trans ?_
  exact le_trans (liminf_le_liminf (.of_forall fun i => hb (σ i))) hh.liminf_eq.le

theorem of_schwartz (hp : 1 ≤ p) (hA : 0 < A)
    (h : ∀ g : 𝓢(X,ℂ), eLpNorm (T (g.toLp 2)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal A * eLpNorm g (ENNReal.ofReal p) volume) :
    Estimate T p A := by
  intro f
  have hm := (Lp.stronglyMeasurable f).measurable
  have hp' := ENNReal.one_le_ofReal.mpr hp
  by_cases hf : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · rw [hf,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA).ne']
    exact le_top
  have hf' : MemLp f (ENNReal.ofReal p) volume :=
    ⟨(Lp.memLp f).1,lt_top_iff_ne_top.mpr hf⟩
  obtain ⟨ρ,_⟩ := Sobolev.exists_unit_mollifier (V := X)
  let r (n : ℕ) := 1 / ((n:ℝ) + 1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he := transfer (T := T) (A := A) hp (Lp.memLp f) hf' (truncate f)
    (fun n => truncate_memLp hm n _) (fun n => truncate_memLp hm n _)
    (truncate_tendsto (by norm_num) (by simp) (Lp.memLp f))
    (truncate_tendsto hp' ENNReal.ofReal_ne_top hf')
  rw [Lp.toLp_coeFn] at he
  apply he
  intro n
  let g (i : ℕ) := ρ.convolve (hr i) (truncate f n)
  have h₂ := truncate_memLp hm n 2
  have hk (i) : HasCompactSupport (g i) := ρ.compact_convolve (hr i) (truncate_compact f n)
  have hs (i) : ContDiff ℝ ∞ (g i) :=
    ρ.contDiff_convolve (hr i) (h₂.locallyIntegrable (by norm_num))
  have hg (q) (i) : MemLp (g i) q volume := (hs i).continuous.memLp_of_hasCompactSupport (hk i)
  refine transfer hp h₂ (truncate_memLp hm n _) g (hg _) (hg _)
    (ρ.tendsto_convolve (by norm_num) (by simp) h₂ hr hlim)
    (ρ.tendsto_convolve hp' ENNReal.ofReal_lt_top (truncate_memLp hm n _) hr hlim) ?_
  exact fun i => h ((hk i).toSchwartzMap (hs i))

end Curvature.Elliptic.CZ.Interpolation
