import Curvature.Bel.Balance.Cut
import Curvature.Bel.Balance.Finiteness
import Curvature.Bel.OtherTraces

/-!
# Comparison balance with the graph input retained

For Lemma 19.45 (`st:fd021-1:comparison-balance`), the closed upper
time and optical faces are the two outputs. Only the graph and optional
lower time face contribute inputs.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace OpenData

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P) {p : ChartPoint}

theorem trace_balance (hP : ChartSmooth R.O P)
    (hn : ∀ p ∈ R.O, ∀ X, R.futureCausal p X → 0 ≤ P p X) :
    (∫ p in c.D ∩ R.leaf c.ell, P p (R.T p) ∂R.leafMeasure c.ell) +
      (∑ o : c.Opt, ∫ p in c.D ∩ o.val.1.level o.val.2,
        P p (o.val.1.L p) ∂o.val.1.measure o.val.2) ≤
      A.input c.graph +
      (∑ s : c.Low, ∫ p in c.D ∩ R.leaf s.val, P p (R.T p) ∂R.leafMeasure s.val) +
      ∫ p in c.D, R.Divergence (R.current P) p ∂R.volumeMeasure := by
  have H := A.cut_balance hP
  obtain ⟨ht,hs,hl,hb⟩ := A.other_traces hn
  simp only [input,output,ht,hs,hl,hb,add_zero] at H
  exact H.trans_eq (add_comm _ _)

end OpenData
end Curvature.Bel
