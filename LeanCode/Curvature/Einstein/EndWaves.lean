import Curvature.Einstein.EndWaves.Slab
import Curvature.Einstein.EndWaves.Wave

/-!
# Uniform graph bounds on increasing parts of the end

Lemma 1.22, `st:fe001-1:waves`. The open strip has twice the requested
half-width. All the constants and the harmonic chart precede the outer
radius. At each radius one wave works for all the graphs, with every
ordered ambient derivative through the specified order.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves
open Weighted (exterior)
open Weighted.TensorChange (Comparable)

theorem waves (D : MaximalData) (haf : D.AsymptoticallyFlat) {m : ℕ}
    (hm : 1 ≤ m) (hP : D.P m < ⊤) :
    ∃ (s : ℝ) (c : Harmonic.ExteriorChart D.metric s (25/8)) (r a d B : ℝ),
      1 < s ∧ IsCompact c.y.sourceᶜ ∧ s+2 < r ∧ 0 < a ∧ 0 < d ∧ 1 ≤ B ∧
      (∀ y ∈ exterior s, Comparable (c.G y) 4⁻¹ 4) ∧
      ∀ R, r + 20 < R → ∃ g : X → Sym 4, Wave m r R a d B c.G (c.J D.k) g := by
  obtain ⟨s,c,h,k,T,H,M,C,hc,ht,hT,hM,hu⟩ := common_time D haf hm hP
  obtain ⟨a,d,B,ha,hd,hB,hw⟩ := wave_constants hm hT hM
  refine ⟨s,c,s+3,a,d,B,ht.large,hc,by linarith,ha,hd,hB,ht.bounds,fun R hR => ?_⟩
  obtain ⟨G,U,sol,data,hs,hv⟩ := hu R hR
  obtain ⟨hh,hk⟩ := ht.agree R hR
  exact ⟨Iteration.metricField G, hw sol data hh hk hs hv⟩

end Curvature.Einstein.EndWaves
