import Curvature.Bel.Comparison.Quantities
import Curvature.Bel.VacuumCurrent

/-!
# The scalar trace in the deformation term

Lemma 19.49 (`st:bel:comparison-cuts:balance`), part (3).
The original spatial trace is computed before either spatial index
is summed against the second form. Maximality removes it pointwise.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Region
variable (R : Region) {p : ChartPoint} (e : Basis Slot ℝ ChartPoint)

def spatialBelTrace (p : ChartPoint) :=
  ∑ i : Spatial, entries e (R.bel p) i.succ i.succ 0 0

def spatialBelTracePart (p : ChartPoint) (i j : Spatial) :=
  R.spatialBelTrace e p / 3 * (if i = j then 1 else 0)

theorem spatial_trace_zero (hp : p ∈ R.O)
    (hf : Observer.LorentzFrame (R.g p).toBilinForm e 0) (ht : e 0 = R.T p) :
    (∑ i : Spatial, ∑ j : Spatial,
      R.spatialBelTracePart e p i j * R.k p (e i.succ) (e j.succ)) = 0 :=
  R.trace_term_zero hp e hf ht (R.spatialBelTrace e p / 3)

theorem remove_trace (hp : p ∈ R.O)
    (hf : Observer.LorentzFrame (R.g p).toBilinForm e 0) (ht : e 0 = R.T p) :
    (∑ i : Spatial, ∑ j : Spatial,
      (entries e (R.bel p) i.succ j.succ 0 0 - R.spatialBelTracePart e p i j) *
        R.k p (e i.succ) (e j.succ)) =
    ∑ i : Spatial, ∑ j : Spatial,
      entries e (R.bel p) i.succ j.succ 0 0 * R.k p (e i.succ) (e j.succ) := by
  simp only [sub_mul,Finset.sum_sub_distrib,R.spatial_trace_zero e hp hf ht,sub_zero]

end Region
end Curvature.Bel
