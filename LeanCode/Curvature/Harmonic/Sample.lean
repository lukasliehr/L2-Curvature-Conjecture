import Curvature.Harmonic.Buffer
import Mathlib.Analysis.Complex.Exponential

/-!
# Sampling inside the harmonic radius

`st:fd019-2:sample-chart`. Strictly undershooting the supremum also works
for infinite radius and when the supremum is never attained.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] {g : BilinearField I M} {hg : IsRiemannian I g}
    {p : M} {r r₀ ε : ℝ}

theorem chart_below (hr : 0 < r) (h : ENNReal.ofReal r < radius hg ε p) :
    ∃ χ, IsHarmonicChart hg p r ε χ := by
  obtain ⟨s,hs⟩ := lt_iSup_iff.mp h
  obtain ⟨χ,hχ⟩ := lt_iSup_iff.mp hs
  obtain ⟨hc,he⟩ := lt_iSup_iff.mp hχ
  have hrs := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp he
  letI := hg.emetric
  have hz : hg.edist p p = 0 := edist_self p
  have hp : p ∈ hg.spatialBall p s := by
    change hg.edist p p < _
    rw [hz]
    exact ENNReal.ofReal_pos.mpr hc.positive
  exact ⟨_, restriction hc hp hr (by rw [hz, ENNReal.toReal_zero, sub_zero]; exact hrs.le)⟩

theorem sample_chart (hr : 0 < r₀) (hε : ε ∈ Ioc (0:ℝ) (1/20))
    (h : ENNReal.ofReal r₀ ≤ radius hg ε p) (hk : IsCompact (closedBall hg p (r₀/2))) :
    ∃ χ, IsHarmonicChart hg p (r₀/2) ε χ ∧ ball 0 (4*r₀/10) ⊆ χ.target := by
  obtain ⟨χ,hχ⟩ := chart_below (half_pos hr)
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hr).le).mpr (half_lt_self hr)).trans_le h)
  have hU := lower_inclusion hg hχ.atlas (Real.exp_pos ε) hχ.positive hχ.source hχ.centered
    (fun y hy v => (hχ.comparison y hy v).2) hk
  refine ⟨χ,hχ,(ball_subset_ball ?_).trans hU⟩
  have hb : Real.sqrt (Real.exp ε) ≤ 5/4 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, (Real.exp_bound_div_one_sub_of_interval
      hε.1.le (by linarith [hε.2])).trans ?_⟩
    rw [div_le_iff₀ (by linarith [hε.2])]
    linarith [hε.2]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (Real.exp_pos ε))]
  nlinarith

end Curvature.Harmonic
