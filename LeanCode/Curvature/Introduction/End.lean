import Curvature.Introduction.End.Chart
import Curvature.Introduction.End.Weights

/-!
# One-ended asymptotically flat data

Definition 1.6 (`def:af-data`). The orders and weights concern the
full exterior. The same compact complement and diffeomorphism must
give both finite sums.
-/

open Filter MeasureTheory Module Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalData
open Weighted (MemWeighted exterior JetIndex weight degree vol)
open Sobolev (axis)

variable (D : MaximalData)

/-- A particular end chart works for both fields. -/
def Decays (c : EndChart D.M) : Prop :=
  MemWeighted (exterior 1) 2 (-1/2) (c.metricArray D.g) ∧
  MemWeighted (exterior 1) 1 (-3/2) (c.array D.k)

def AsymptoticallyFlat : Prop := ∃ c : EndChart D.M, D.Decays c

theorem decays_iff (c : EndChart D.M) :
    D.Decays c ↔
      (∑ α : JetIndex 2, ∫⁻ x, ENNReal.ofReal (weight x ^ (2 * ((degree α.val : ℝ) - 1)) *
        ∑ i : Fin 3, ∑ j : Fin 3, |Mixed.derivs axis α.val
          (fun y => c.metricArray D.g y (i,j)) x| ^ 2) ∂vol (exterior 1)) < ⊤ ∧
      (∑ α : JetIndex 1, ∫⁻ x, ENNReal.ofReal (weight x ^ (2 * (degree α.val : ℝ)) *
        ∑ i : Fin 3, ∑ j : Fin 3, |Mixed.derivs axis α.val
          (fun y => c.array D.k y (i,j)) x| ^ 2) ∂vol (exterior 1)) < ⊤ :=
  and_congr (Initial.metric_weight_iff (c.metricArray_smooth D.metric))
    (Initial.second_weight_iff (c.array_smooth D.regular))

theorem decays_congr (c : EndChart D.M) {A B : Weighted.X → EndChart.Array}
    (hg : c.metricArray D.g =ᵐ[vol (exterior 1)] A)
    (hk : c.array D.k =ᵐ[vol (exterior 1)] B) :
    D.Decays c ↔ MemWeighted (exterior 1) 2 (-1/2) A ∧ MemWeighted (exterior 1) 1 (-3/2) B :=
  ⟨fun h => ⟨h.1.congr hg,h.2.congr hk⟩,fun h => ⟨h.1.congr hg.symm,h.2.congr hk.symm⟩⟩

end Curvature.MaximalData
