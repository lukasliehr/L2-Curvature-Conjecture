import Curvature.Measure.Coarea.FoliationChart.Interval

/-!
# Intermediate values on a closed interval

Part 18, `st:xb-181:interval-values`. The two endpoint values may
occur in either order. The interval may be a singleton.
-/

open Set

namespace Curvature

theorem interval_values_on {u v : ℝ} (hu : u ≤ v) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc u v))
    {c : ℝ} (hc : c ∈ uIcc (w u) (w v)) : ∃ s ∈ Icc u v, w s = c :=
  (Coarea.interval_values ordConnected_Icc hw).2 u (left_mem_Icc.mpr hu)
    v (right_mem_Icc.mpr hu) hu hc

theorem interval_values {u v : ℝ} (hu : u ≤ v) {w : Icc u v → ℝ} (hw : Continuous w)
    {c : ℝ} (hc : c ∈ uIcc (w ⟨u,left_mem_Icc.mpr hu⟩) (w ⟨v,right_mem_Icc.mpr hu⟩)) :
    ∃ s : Icc u v, w s = c := by
  let f (z : ℝ) := if hz : z ∈ Icc u v then w ⟨z,hz⟩ else 0
  have he (z) (hz : z ∈ Icc u v) : f z = w ⟨z,hz⟩ := dif_pos hz
  have hf : ContinuousOn f (Icc u v) :=
    continuousOn_iff_continuous_restrict.mpr (hw.congr (fun z => (he z z.property).symm))
  rw [← he,← he] at hc
  obtain ⟨s,hs,h⟩ := interval_values_on hu hf hc
  exact ⟨⟨s,hs⟩,(he s hs).symm.trans h⟩

end Curvature
