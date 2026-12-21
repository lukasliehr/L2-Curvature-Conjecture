import Curvature.ScalarRegion.ConnectionProducts.Hessian
import Curvature.ScalarRegion.ConnectionProducts.Divergence

/-!
# The signed trace of the tensor Hessian

Lemma 124.8 (`st:fm187-1:connection-products`). Trace the two new
lower indices in the actual frame. The trace of the derivative slot
combines with the entry derivatives to give the external divergence
Q, hence its temporal component, acceleration and spatial divergence.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Tensor Chart Cap
open Connection (Setting Mat sign D)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {t : M → ℝ} {p : M}
    (C : Setting I g t) (b : Basis Slot ℝ E)
    {r s : ℕ} {Z : Ambient I M r s} {O : Set M}

theorem divergence_action (p : M) (W : Entries Slot r s) :
    (∑ a, sign a • curvatureAction (divergenceTerm C a p) W) =
      -curvatureAction (Connection.matrix C.T (C.A 0) p) W + curvatureAction (C.Pi p) W := by
  have he : C.Q p = ∑ a, sign a • divergenceTerm C a p := divMatrix_eq C p
  have h := congrArg (actionLeft W) (he.symm.trans (C.Q_eq p))
  simp only [map_sum,map_smul,map_add,map_neg] at h
  exact h

theorem traced_hessian (ho : IsOpen O) (hz : Cartan.TensorSmoothOn I b Z O) (hp : p ∈ O) :
    tensorBox C b Z p - scalarBox C Z p =
      2 • (∑ i : Spatial, curvatureAction (C.A i.succ p) (dz C i.succ Z p)) -
      2 • curvatureAction (C.A 0 p) (dz C 0 Z p) -
      curvatureAction (Connection.matrix C.T (C.A 0) p) (array C Z p) +
      curvatureAction (C.Pi p) (array C Z p) +
      (∑ i : Spatial, curvatureAction (C.A i.succ p)
        (curvatureAction (C.A i.succ p) (array C Z p))) -
      curvatureAction (C.A 0 p) (curvatureAction (C.A 0 p) (array C Z p)) := by
  have hs : scalarBox C Z p = ∑ a, sign a • scalarTerm C a Z p :=
    scalarBox_eq C b hz hp
  simp only [tensorBox,diagonal C b ho hz hp,smul_add,Finset.sum_add_distrib,
    divergence_action,hs]
  simp only [Fin.sum_univ_succ (n := 3),Connection.sign_zero,Connection.sign_succ,
    one_smul,neg_one_smul,two_smul,Finset.sum_add_distrib]
  abel

end Curvature.ScalarRegion.ConnectionProducts
