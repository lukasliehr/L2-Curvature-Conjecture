import Curvature.Bel.Cuts.ClosedDivergence.Pass
import Curvature.Bel.Cuts.FaceLimits

/-!
# Divergence inequality with closed output faces

Lemma 19.36 (`st:fd021-1:closed-divergence`). Only intersections of
two distinct selected faces need to have zero face measure. All other
faces contribute their positive input part separately.
-/

open Filter MeasureTheory Set
open scoped ContDiff Classical

namespace Curvature.Bel.Cuts.Data

variable {ι : Type*} [Fintype ι] (d : Data ι) {V : ChartPoint → ChartPoint}

theorem closed_divergence (hV : ContDiffOn ℝ ∞ V d.U)
    (hn : ∀ i ∈ d.S, ∀ j ∈ d.S, i ≠ j → d.σ i (d.face i ∩ d.face j) = 0) :
    (∑ i ∈ Finset.univ.filter (· ∈ d.S), ∫ x in d.face i, -d.action i V x ∂d.σ i) ≤
      (∫ x in d.D, divergence V x) +
      ∑ i ∈ Finset.univ.filter (· ∉ d.S), ∫ x in d.face i, max (d.action i V x) 0 ∂d.σ i := by
  obtain ⟨C⟩ := d.exists_cutoff
  exact C.pass hV (C.selected_limit hV.continuousOn hn) (C.unselected_limit hV.continuousOn)

end Curvature.Bel.Cuts.Data
