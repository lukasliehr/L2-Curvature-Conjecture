import Curvature.Bel.Balance.Traces
import Curvature.Bel.GraphInput

/-!
# Comparison balance for a causal covector

Lemma 19.45 (`st:fd021-1:comparison-balance`). Nonnegativity on the
future cone controls the graph input. The volume integral remains
signed. The finiteness statement on every compact portion is
`balance_integrable`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

theorem balance {R : Region} (c : Restrictions R) {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    (hP : ChartSmooth R.O P) (hpos : ∀ p ∈ R.O, ∀ X, R.futureCausal p X → 0 ≤ P p X) :
    (∫ p in c.D ∩ R.leaf c.ell, P p (R.T p) ∂R.leafMeasure c.ell) +
      (∑ o : c.Opt, ∫ p in c.D ∩ o.val.1.level o.val.2,
        P p (o.val.1.L p) ∂o.val.1.measure o.val.2) ≤
      (∫ p in R.initial, P p (R.T₀ p) ∂R.initialMeasure) +
      (∑ s : c.Low, ∫ p in c.D ∩ R.leaf s.val, P p (R.T p) ∂R.leafMeasure s.val) +
      ∫ p in c.D, R.Divergence (R.current P) p ∂R.volumeMeasure := by
  obtain ⟨A,_⟩ := realization c hP
  obtain ⟨he,hle⟩ := A.graph_input hP hpos
  exact (A.trace_balance hP hpos).trans (add_le_add_left
    (add_le_add_left (he.trans_le hle) _) _)

end Curvature.Bel
