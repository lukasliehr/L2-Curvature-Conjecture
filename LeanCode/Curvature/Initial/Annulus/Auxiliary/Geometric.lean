import Curvature.Initial.Annulus.Auxiliary.Geometric.Pointwise
import Curvature.Initial.Annulus.Auxiliary.Geometric.Majorant

/-!
# Geometric low estimates from Cartesian orders two and one

Lemma 46.3 (`st:initial-defects:aux`), final step of part (4).
The same numerical constant works for all elliptic auxiliary data.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary
open Parabolic
open Geometric (majorant_bound ricci_norm tensor_norm derivative_norm_le)

theorem geometric : ∃ K : ℝ, 1 ≤ K ∧ ∀ {g k : Graph.Field}
    (_h : Continuation.Data 1 (1/2) 2 g k) {A : ℝ}, 0 ≤ A →
    cartesianNorm g k ≤ ENNReal.ofReal A →
      Continuity.geometricNorm g k ≤ ENNReal.ofReal (K*A*(1+A)) := by
  refine ⟨3*(4*2000000*1024),by norm_num,?_⟩
  intro g k h A hA hc
  have hb := majorant_bound h hA hc
  have hh : (0:ℝ) ≤ 2000000 := by norm_num
  refine (add_le_add (add_le_add (hb.transfer h hh (ricci_norm h))
    (hb.transfer h hh (tensor_norm h))) (hb.transfer h hh (derivative_norm_le h))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Curvature.Initial.Annulus.Auxiliary
