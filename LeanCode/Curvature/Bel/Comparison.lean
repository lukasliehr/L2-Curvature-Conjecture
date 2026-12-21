import Curvature.Bel.Comparison.Estimates
import Curvature.Bel.Comparison.Trace
import Curvature.Bel.Comparison.Observer

/-!
# Closed curvature cuts of the comparison region

Lemma 19.49 (`st:bel:comparison-cuts:balance`). The time-only estimate
requires no phase. A single phase gives all three optical estimates and
the past-window output is taken at the earlier of the two upper times.
The signed estimates imply the corresponding absolute ones by
`Comparison.absolute_bulk`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Comparison
variable {R : Region}

theorem time_cuts (R : Region) (t : ℝ) :
    (t ≤ R.final →
      R.energy (untilTime R t) t ≤ R.initialEnergy + R.bulk (untilTime R t) ∧
      R.initialEnergy + R.bulk (untilTime R t) ≤ R.initialEnergy + |R.bulk (untilTime R t)|) ∧
    (R.final < t →
      R.energy R.omega t = 0 ∧ R.energy R.omega t ≤ R.initialEnergy + |R.bulk R.omega|) :=
  ⟨time_balance R t,late_balance R t⟩

theorem optical_cuts (Q : Phase R) (v : ℝ) :
    Q.flux v (optical Q v) + R.energy (optical Q v) R.final ≤
      R.initialEnergy + R.bulk (optical Q v) ∧
    ∀ s, Q.flux v (plus Q v s) + R.energy (plus Q v s) R.final ≤
      R.initialEnergy + R.energy (plus Q v s) s + R.bulk (plus Q v s) ∧
    Q.flux v (minus Q v s) + R.energy (minus Q v s) (min s R.final) ≤
      R.initialEnergy + R.bulk (minus Q v s) :=
  ⟨optical_balance Q v,fun s => ⟨plus_balance Q v s,minus_balance Q v s⟩⟩

/-- The signed bulk density, with its spatial trace contribution
displayed separately. This statement has no phase parameter. -/
theorem deformation (R : Region) {p : ChartPoint} (hp : p ∈ R.O)
    (e : Basis Slot ℝ ChartPoint) (hf : Observer.LorentzFrame (R.g p).toBilinForm e 0)
    (ht : e 0 = R.T p) :
    R.Divergence (R.current R.P) p =
      3 * (∑ i : Spatial, entries e (R.bel p) i.succ 0 0 0 *
        fderivWithin ℝ (Real.log ∘ R.n) R.O p (e i.succ)) +
      3 * (∑ i : Spatial, ∑ j : Spatial, entries e (R.bel p) i.succ j.succ 0 0 *
        R.k p (e i.succ) (e j.succ)) ∧
    (∑ i : Spatial, ∑ j : Spatial,
      R.spatialBelTracePart e p i j * R.k p (e i.succ) (e j.succ)) = 0 :=
  ⟨R.vacuum_current hp e hf ht,R.spatial_trace_zero e hp hf ht⟩

end Comparison
end Curvature.Bel
