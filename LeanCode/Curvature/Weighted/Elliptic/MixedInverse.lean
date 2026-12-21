import Curvature.Weighted.Elliptic.MixedInverse.Transfer
import Curvature.Weighted.Elliptic.GraphRecovery

/-!
# Mixed inverses at a shifted weight

For `st:fd030-3:inverse`, lift the weighted operator to the full
mixed spaces. The inverse cost retains the uniform graph coefficient
and the given weighted inverse bound separately.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {δ : ℝ} {V : M → ℝ} {B W : ℝ≥0∞}

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem mixed_inverse (hV : A.Mixed V) (hd : δ ∈ Ico (-1/2:ℝ) 0)
    (hB : A.Bg ≤ B) (hV₄ : eLpNorm V 4 A.μ ≤ W) (hb : B < ⊤) (hw : W < ⊤)
    (L : A.Space 2 δ ≃L[ℝ] A.Space 0 (δ-2))
    (hL : ∀ x, A.repr (L x) =ᵐ[A.μ] operator hg V (A.repr x))
    {CH : ℝ} (hc : 1 ≤ CH) (hCH : ∀ y, ‖L.symm y‖ ≤ CH * ‖y‖) :
    ∃ T : A.XSpace δ ≃L[ℝ] A.Y δ,
      (∀ x, A.yRepr δ (T x) =ᵐ[A.μ] operator hg V (A.reprX x)) ∧
      ∀ y, ‖T.symm y‖ ≤ ((1+(A.graphCost A.Λ B W hd).toReal)*CH +
        (A.graphCost A.Λ B W hd).toReal) * ‖y‖ :=
  A.mixed_inverse_of_estimates (fun {_} hu => A.graph_recovery_le hV hd hB hV₄ hb hu)
    (A.graphCost_finite A.Λ B hd hw) L hL hc hCH

end Curvature.Weighted.Elliptic.AtlasData
