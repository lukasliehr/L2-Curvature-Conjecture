import Curvature.Restart.WeightedData.Continuity.Jets
import Curvature.Restart.WeightedData.Continuity.Rate
import Curvature.Restart.WeightedData.Time

/-!
# Compact energies at the attained ends

Metric comparison follows by testing the quadratic form on a
fixed vector and passing to the terminal limit. Continuity of the
integrand on the time interval times the support suffices to pass
the estimates for each compact multiplier to the closed interval.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

open scoped Matrix

variable {J : Set ℝ} {a b Λ R M C K : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ}

theorem extend_le (hb : 0 < b) (hi : Ico 0 b ⊆ J) (hj : J ⊆ Icc 0 b)
    {f v : ℝ → ℝ} (hf : ContinuousOn f J) (hv : ContinuousOn v J)
    (he : ∀ t ∈ Ico 0 b, f t ≤ v t) : ∀ t ∈ J, f t ≤ v t := by
  intro t ht
  haveI := mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ico hb.ne).symm.subset (hj ht))
  refine le_of_tendsto_of_tendsto ((hf t ht).mono hi).tendsto ((hv t ht).mono hi).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using he s hs

theorem terminal_metric (h : Evolution R Λ M b g k n) (ht : Terminal R b g k)
    (t : ℝ) (hJ : t ∈ Icc 0 b) : RicciCoordinates.Comparable (exterior R) Λ (g t) := by
  refine ⟨(h.slice 0 ⟨le_rfl,h.end_pos⟩).metric.lower,
    (slice_smooth ht.g_smooth hJ).continuousOn,?_,?_⟩
  · intro x hx
    rcases hJ.2.eq_or_lt with he|hl
    · subst t
      exact Matrix.isHermitian_iff_isSymm.mp (ht.positive x hx).isHermitian
    · exact (h.slice t ⟨hJ.1,hl⟩).metric.symmetric x hx
  · intro x hx v
    have hc : ContinuousOn (fun s => g s x) (Icc 0 b) :=
      ht.g_smooth.continuous.comp (f := fun s => (s,x))
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs,hx⟩)
    have hq : ContinuousOn (fun s => v.ofLp ⬝ᵥ g s x *ᵥ v.ofLp) (Icc 0 b) :=
      (show Continuous (fun p : Mat => v.ofLp ⬝ᵥ p *ᵥ v.ofLp) from
        continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).comp_continuousOn hc
    exact ⟨extend_le h.end_pos Ico_subset_Icc_self Subset.rfl continuousOn_const hq
      (fun s hs => ((h.slice s hs).metric.bounds x hx v).1) t hJ,
      extend_le h.end_pos Ico_subset_Icc_self Subset.rfl hq continuousOn_const
        (fun s hs => ((h.slice s hs).metric.bounds x hx v).2) t hJ⟩

structure Window (J : Set ℝ) (R Λ b : ℝ) (g k : ℝ → X → Mat) : Prop where
  pos : 0 < b
  radius : 1 ≤ R
  inner : Ico 0 b ⊆ J
  outer : J ⊆ Icc 0 b
  metric : ∀ t ∈ J, RicciCoordinates.Comparable (exterior R) Λ (g t)
  hg : Joint J R g
  hk : Joint J R k

namespace Window

theorem half (h : Evolution R Λ M b g k n) : Window (Ico 0 b) R Λ b g k :=
  ⟨h.end_pos,(h.slice 0 ⟨le_rfl,h.end_pos⟩).radius,Subset.rfl,Ico_subset_Icc_self,
    fun t ht => (h.slice t ht).metric,h.g_smooth,h.k_smooth⟩

theorem full (h : Evolution R Λ M b g k n) (ht : Terminal R b g k) :
    Window (Icc 0 b) R Λ b g k :=
  ⟨h.end_pos,(h.slice 0 ⟨le_rfl,h.end_pos⟩).radius,Ico_subset_Icc_self,Subset.rfl,
    terminal_metric h ht,ht.g_smooth,ht.k_smooth⟩

variable (h : Window J R Λ b g k)
include h

theorem zero : (0:ℝ) ∈ J := h.inner ⟨le_rfl,h.pos⟩

theorem continuous {A : ℝ} {m : X → ℝ} (hm : Multiplier R A m) :
    ContinuousOn (fun t => energy R (g t) (k t) m) J := by
  have hc := Joint.density_smooth h.hg h.hk (fun _ ht => slice_smooth h.hg ht)
    (fun t ht => (h.metric t ht).positive) hm
  have hs : J ×ˢ tsupport m ⊆ J ×ˢ (exterior R : Set X) := Set.prod_mono Subset.rfl hm.support
  have hi := continuousOn_setIntegral_compact (μ := volume)
    (show IsCompact (tsupport m) from hm.compact) (hc.continuous.mono hs)
  have he (s : ℝ) := compact_eq hm (f := density (g s) (k s) m) (fun _ hx => density_off _ _ hx)
  simp only [he] at hi
  exact hi

theorem growth_on {E : ℝ → ℝ} (ha : b ≤ a) (hc : 0 ≤ C) (hE : ContinuousOn E J)
    (hn : ∀ t ∈ Ico 0 b, 0 ≤ E t)
    (hd : ∀ t ∈ Ico 0 b, ∃ d : ℝ, HasDerivWithinAt E d (Ici 0) t ∧ |d| ≤ C * (1+E t))
    (hk : E 0 ≤ K) :
    let N := Real.exp (C*a) * (1+K)
    (∀ t ∈ J, 1 + E t ≤ N) ∧ ∀ s ∈ J, ∀ t ∈ J, |E t - E s| ≤ C * N * |t-s| := by
  intro N
  obtain ⟨hu,hl⟩ := growth h.pos ha hc hn hd hk
  refine ⟨extend_le h.pos h.inner h.outer (continuousOn_const.add hE) continuousOn_const hu,?_⟩
  intro s hs t ht
  refine extend_le h.pos h.inner h.outer (f := fun z => |E t - E z|)
    (v := fun z => C * N * |t-z|) (continuousOn_const.sub hE).abs
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id).abs) ?_ s hs
  intro u hu
  exact extend_le h.pos h.inner h.outer (hE.sub continuousOn_const).abs
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs) (hl u hu) t ht

end Window
end Curvature.Restart.Exterior.Continuity
