import Curvature.Hilbert.Commuted.Bilinear
import Curvature.Hilbert.Commuted.Parallel

/-!
# Smooth fields obtained by fixed contraction schemes

Every expression is parallel in its tensor operations. Its covariant
derivative along a vector is the sum of the derivatives of the two
input fields.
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

def field (a : Op r s t) (P : Field X M 0 r) (Q : Field X M 0 s) : Field X M 0 t :=
  fun p => a.eval (hg.flat p) (P p) (Q p)

variable {P : Field X M 0 r} {Q : Field X M 0 s}
    (hP : Rg P univ) (hQ : Rg Q univ)

theorem regular (a : Op r s t) (hP : Rg P univ) (hQ : Rg Q univ) :
    Rg (a.field hg P Q) univ := by
  induction a with
  | tensor => exact hP.product hQ
  | perm a e ih => exact reindex_regular e ih
  | trace a ih => exact trace_regular hg ih

theorem along (a : Op r s t) (hP : Rg P univ) (hQ : Rg Q univ)
    (V : TangentField X M) (p : M) :
    covAlong b hg.toSmoothMetric V (a.field hg P Q) p =
      a.eval (hg.flat p) (covAlong b hg.toSmoothMetric V P p) (Q p) +
      a.eval (hg.flat p) (P p) (covAlong b hg.toSmoothMetric V Q p) := by
  induction a with
  | tensor => exact covAlong_product hg.toSmoothMetric V isOpen_univ (mem_univ p) hP hQ
  | perm a e ih =>
    refine (cov_reindex hg e (a.regular hg hP hQ) V p).trans ?_
    rw [ih]
    exact (permLinear e).map_add _ _
  | trace a ih =>
    refine (cov_trace hg (a.regular hg hP hQ) V p).trans ?_
    rw [ih]
    exact (traceLinear (hg.flat p)).map_add _ _

end Op
end Curvature.Hilbert.Commuted
