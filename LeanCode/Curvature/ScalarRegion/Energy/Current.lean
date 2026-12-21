import Curvature.ScalarRegion.Energy.Current.Scalar
import Curvature.ScalarRegion.Energy.Current.Value
import Curvature.ScalarRegion.Energy.Current.Flux

/-!
# The scalar cut currents

Lemma 124.7 (`st:fm187-1:cut-energy`), pointwise identities. In the
derivative current keep the contraction against each column of the
second form inside the absolute value used in the energy estimate.
See also `top_energy`, `null_energy`, `Field.top_value` and `div_value`.
-/

open Filter Module Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.Frame
open Bel

variable {R : CutData} (F : Frame R) {K : Type*} [Fintype K] (Z : Field R K)
    {p : ChartPoint}

theorem div_energy (hp : p ∈ R.Ω) :
    R.div (R.current (Z.P .energy)) p =
      -(∑ m, F.source (Z.z m) p * Z.d m p (R.T p)) +
      (∑ j : Spatial, ∑ m, (∑ i : Spatial, F.k p i j * Z.d m p (F.e p i.succ)) *
        Z.d m p (F.e p j.succ)) +
      ∑ i : Spatial, F.a p i * ∑ m, Z.d m p (F.e p i.succ) * Z.d m p (R.T p) := by
  rw [F.div_components Z hp,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

end Curvature.ScalarRegion.Frame
