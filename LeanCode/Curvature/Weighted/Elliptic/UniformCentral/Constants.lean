import Curvature.Weighted.Elliptic.UniformCentral.Radius
import Curvature.Weighted.Elliptic.Critical.Estimate

/-!
# Choosing the uniform inverse coefficient

Lemma 16.38 (`st:fd016-2:central`). The cost, exterior radius,
Sobolev constant and all buffer parameters are fixed by the data and
the real potential budget. The inverse on the weighted spaces is the
one already identified with the unique energy solution.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.JacobiData

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    (D : JacobiData M) {P : ℝ}

variable [MeasurableSpace M] [BorelSpace M]

def centralCost (P : ℝ) :=
  max 1 (D.core.inverseCost D.Λ (D.outerRadius P) (D.recoveryCost P) *
    (1 + D.core.energyConstant D.Λ + D.core.sobolevConstant D.Λ * D.core.energyConstant D.Λ))

theorem centralCost_one (P : ℝ) : 1 ≤ D.centralCost P := le_max_left _ _

def sobolevBound := max 1 (D.core.sobolevConstant D.Λ)

theorem sobolevBound_one : 1 ≤ D.sobolevBound := le_max_left _ _

namespace Member

variable {g k : BilinearField I M} {hg : IsRiemannian I g}
    {D} (h : D.Member hg k) {Z : M → ℝ}

theorem sobolev : h.atlas.Sg ≤ D.sobolevBound := le_max_right _ _

end Member
end Curvature.Weighted.Elliptic.JacobiData
