import Curvature.Graph.Shifted.Hilbert.Transport
import Curvature.Weighted.Elliptic.Critical

/-!
# A common shifted Hilbert inverse

Hilbert portion of `st:fd030-3:inverse`. The two bounds are uniform
hypotheses on the central inverse and on its correction terms. No
metric-specific radius or auxiliary constant enters the choice of
the shift or the cost on the shifted spaces.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) {V : M → ℝ}
    (hV : A.Potential V) {K W : ℝ}

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem shifted_hilbert (hK : 1 ≤ K) (hW : 1 ≤ W)
    (hk : ∀ y, ‖A.inverse hV y‖ ≤ K * ‖y‖)
    (hw : ‖A.firstCorrection‖ + ‖A.secondCorrection‖ ≤ W) :
    ∃ L : A.Space 2 (shiftIndex K W) ≃L[ℝ] A.Space 0 (shiftIndex K W - 2),
      (∀ x, A.repr (L x) =ᵐ[A.μ] operator hg V (A.repr x)) ∧
        ∀ y, ‖L.symm y‖ ≤ A.shiftCost K W * ‖y‖ := by
  obtain ⟨B,hB,hn⟩ := shift_perturbation (A.J hV) (A.inverse hV)
    A.firstCorrection A.secondCorrection (A.inverse_J hV) (A.J_inverse hV) hK hW hk hw
  have he : shiftIndex K W - 2 = shiftEpsilon K W - 5/2 := by rw [shiftIndex]; ring
  have hi : shiftIndex K W = shiftEpsilon K W - 1/2 := by rw [shiftIndex]; ring
  rw [he,hi]
  exact A.shift_transport hV hK B hB hn

end AtlasData
end Curvature.Weighted.Elliptic
