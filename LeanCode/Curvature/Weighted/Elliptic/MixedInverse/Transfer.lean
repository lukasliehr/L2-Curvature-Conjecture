import Curvature.Weighted.Elliptic.MixedInverse.Control

/-!
# Lifting a weighted inverse through the fourth-power conditions

The common argument for `st:fd016-2:lapse` and
`st:fd030-3:inverse`. The hypotheses below isolate the two chart
estimates from graph recovery. The fourth norm of the output is
always read on the very same weighted solution.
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
    (A : AtlasData hg) {δ : ℝ} {V : M → ℝ} {H : ℝ≥0∞}

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1700000 in
theorem mixed_inverse_of_estimates (h : A.GraphEstimate V δ H) (hh : H < ⊤)
    (L : A.Space 2 δ ≃L[ℝ] A.Space 0 (δ-2))
    (hL : ∀ x, A.repr (L x) =ᵐ[A.μ] operator hg V (A.repr x))
    {CH : ℝ} (hc : 1 ≤ CH) (hCH : ∀ y, ‖L.symm y‖ ≤ CH * ‖y‖) :
    ∃ T : A.XSpace δ ≃L[ℝ] A.Y δ,
      (∀ x, A.yRepr δ (T x) =ᵐ[A.μ] operator hg V (A.reprX x)) ∧
      ∀ y, ‖T.symm y‖ ≤ ((1+H.toReal)*CH+H.toReal) * ‖y‖ := by
  have hf (x : A.Space 2 δ) : ‖L x‖ₑ ≤ ENNReal.ofReal ‖L.toContinuousLinearMap‖ * ‖x‖ₑ :=
    majorize_enorm (L.toContinuousLinearMap.opNorm_nonneg) (L.toContinuousLinearMap.le_opNorm x)
  have hi (y : A.Space 0 (δ-2)) : ‖L.symm y‖ₑ ≤ ENNReal.ofReal CH * ‖y‖ₑ :=
    majorize_enorm (zero_le_one.trans hc) (hCH y)
  obtain ⟨T,ht,hb⟩ := MixedInverse.lift_equiv (A.mixedDomain δ) (A.mixedSource δ)
    L.toLinearEquiv ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hh hf hi
      (fun x => A.graph_extras h x (L x) (hL x))
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hc)] at hb
  refine ⟨T,fun x => (A.mixedSource_read δ (T x)).symm.trans ?_,hb⟩
  rw [ht]
  exact hL _

end Curvature.Weighted.Elliptic.AtlasData
