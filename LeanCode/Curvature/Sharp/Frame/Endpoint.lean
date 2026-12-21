import Curvature.Sharp.Frame.Core
import Curvature.Sharp.Frame.Extension
import Curvature.Sharp.Frame.TestBounds

/-!
# The order-one frame comparison

Apply the two numerical inequalities on the same compact tests.
Their dense images extend to mutually inverse maps identified
by the original frame map on the order-zero spaces.
-/

open Filter MeasureTheory Set Module Bundle Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Bundle Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)

attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 750000
namespace Leaf
variable {K : ℝ} (L : Leaf K)
variable {r : ℕ}
open Sobolev (Complexified)
open Sobolev.Complexified (embed ofPair)

open Sobolev (Hs)

theorem compact_bounds (f : Test r) :
    ‖L.euclidean f‖ ≤ orderOne K r * ‖L.lift f‖ ∧
      ‖L.lift f‖ ≤ orderOne K r * ‖L.euclidean f‖ := by
  rw [L.lift_norm]
  exact L.test_bounds f.contDiff f.hasCompactSupport (L.euclidean_ae f)

variable (r)

theorem exists_equiv :
    ∃ A : L.Space r ≃L[ℝ] ↥(Hs.realSpace 1 2 (ListSpace r)),
      (∀ u, Hs.realPhysical zero_le_one (A u) = L.read r (L.include₁ r u)) ∧
      (∀ u, ‖A u‖ ≤ orderOne K r * ‖u‖) ∧
      ∀ v, ‖A.symm v‖ ≤ orderOne K r * ‖v‖ :=
  extend_equiv (a := L.lift) (b := L.euclidean) (orderOne_nonneg K r) (L.include₁ r)
    (Hs.realPhysical zero_le_one) (L.read r) (L.include₁_injective r)
    (Hs.realPhysical_injective zero_le_one) L.approximate L.euclidean_dense
    L.lift_sub L.euclidean_sub L.euclidean_value
    (fun f => (L.compact_bounds f).1) (fun f => (L.compact_bounds f).2)

def read₁ : L.Space r ≃L[ℝ] ↥(Hs.realSpace 1 2 (ListSpace r)) := (L.exists_equiv r).choose

theorem read₁_apply (u : L.Space r) :
    Hs.realPhysical zero_le_one (L.read₁ r u) = L.read r (L.include₁ r u) :=
  (L.exists_equiv r).choose_spec.1 u

theorem unread₁_apply (v : Hs.realSpace 1 2 (ListSpace r)) :
    L.include₁ r ((L.read₁ r).symm v) = (L.read r).symm (Hs.realPhysical zero_le_one v) := by
  apply (L.read r).injective
  rw [← L.read₁_apply,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem read₁_bound (u : L.Space r) : ‖L.read₁ r u‖ ≤ orderOne K r * ‖u‖ :=
  (L.exists_equiv r).choose_spec.2.1 u

theorem unread₁_bound (v : Hs.realSpace 1 2 (ListSpace r)) :
    ‖(L.read₁ r).symm v‖ ≤ orderOne K r * ‖v‖ :=
  (L.exists_equiv r).choose_spec.2.2 v

theorem read₁_lift (f : Test r) : L.read₁ r (L.lift f) = L.euclidean f := by
  apply Hs.realPhysical_injective zero_le_one
  rw [L.read₁_apply,L.euclidean_value]

end Leaf
end Curvature.Sharp.Frame
