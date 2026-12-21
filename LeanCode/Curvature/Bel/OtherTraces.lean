import Curvature.Bel.OtherTraces.Optical
import Curvature.Bel.OtherTraces.Time

/-!
# Other trace densities on a comparison cut

Part 4, Lemma 19.44 (`st:fd021-1:other-traces`). The indexed versions
`top_trace`, `side_trace`, `light_trace` and `bottom_trace` apply to any
open realization. Optional faces are indexed by the corresponding
choice, so an absent face contributes an empty sum.
-/

open MeasureTheory Set

namespace Curvature.Bel.OpenData

theorem other_traces {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P)
    (hn : ∀ p ∈ R.O, ∀ X, R.futureCausal p X → 0 ≤ P p X) :
    (∫ p in A.data.face c.top, -A.data.action c.top A.V p ∂A.data.σ c.top) =
      (∫ p in c.D ∩ R.leaf c.ell, P p (R.T p) ∂R.leafMeasure c.ell) ∧
    (∫ p in A.data.face c.side, max (A.data.action c.side A.V p) 0 ∂A.data.σ c.side) = 0 ∧
    (∀ o : c.Opt, (∫ p in A.data.face (c.light o),
        -A.data.action (c.light o) A.V p ∂A.data.σ (c.light o)) =
      ∫ p in c.D ∩ o.val.1.level o.val.2, P p (o.val.1.L p) ∂o.val.1.measure o.val.2) ∧
    (∀ s : c.Low, (∫ p in A.data.face (c.bottom s), max (A.data.action (c.bottom s) A.V p) 0
        ∂A.data.σ (c.bottom s)) =
      ∫ p in c.D ∩ R.leaf s.val, P p (R.T p) ∂R.leafMeasure s.val) :=
  ⟨A.top_trace, A.side_trace hn, A.light_trace, A.bottom_trace hn⟩

end Curvature.Bel.OpenData
