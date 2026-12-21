import Curvature.Bel.Balance.Bulk
import Curvature.Bel.Cuts.ClosedDivergence

/-!
# Signed outputs and positive inputs in the comparison chart

For `st:fd021-1:comparison-balance`, substitute the selected indices and
the geometric bulk identity into the closed-face divergence inequality.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace OpenData

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P) {p : ChartPoint}

def input (i : c.Index) :=
  ∫ p in A.data.face i, max (A.data.action i A.V p) 0 ∂A.data.σ i

def output (i : c.Index) :=
  ∫ p in A.data.face i, -A.data.action i A.V p ∂A.data.σ i

open scoped Classical in
theorem cut_balance (hP : ChartSmooth R.O P) :
    A.output c.top + (∑ o, A.output (c.light o)) ≤
      (∫ p in c.D, R.Divergence (R.current P) p ∂R.volumeMeasure) +
      (A.input c.graph + A.input c.side + ∑ s, A.input (c.bottom s)) := by
  have H := A.data.closed_divergence A.smooth A.null_overlaps
  change (∑ i ∈ Finset.univ.filter (· ∈ A.data.S), A.output i) ≤
    (∫ p in A.data.D, Cuts.divergence A.V p) +
    ∑ i ∈ Finset.univ.filter (· ∉ A.data.S), A.input i at H
  rw [A.selected,c.sum_selected,c.sum_inputs,A.bulk hP] at H
  exact H

end OpenData
end Curvature.Bel
