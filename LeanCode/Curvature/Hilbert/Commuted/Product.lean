import Curvature.Hilbert.Commuted.Field
import Curvature.Hilbert.Commuted.Linearity
import Curvature.Hilbert.CovariantProducts.Lift

/-!
# First derivative of a universal binary contraction

The added derivative slot is always first. Each of the two terms
has the original pairing pattern and a free derivative slot.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor Tensor.WeightedContractions
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t u : ℕ} {p : M}
local notation "b" => Initial.basis
local notation "Rg" => Tensor.RegularOn b ∞
local notation "D" => Tensor.covariantDerivative b hg.toSmoothMetric

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] tangent
namespace Op

theorem derivative (a : Op r s t) {P : Field X M 0 r} {Q : Field X M 0 s}
    (hP : Rg P univ) (hQ : Rg Q univ) :
    D (a.field hg P Q) = a.left.field hg (D P) Q + a.right.field hg P (D Q) := by
  funext p
  apply insert_ext
  intro i
  rw [Pi.add_apply,map_add,covariantDerivative_insert]
  simp only [field]
  rw [
    a.insert_left (hg.flat p) (preferred b p) (hg.symm p),
    a.insert_right (hg.flat p) (preferred b p) (hg.symm p),
    covariantDerivative_insert,covariantDerivative_insert]
  exact a.along hg hP hQ (fun q => preferred b q i) p

end Op
end Curvature.Hilbert.Commuted
