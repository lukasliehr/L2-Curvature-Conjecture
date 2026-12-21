import Curvature.Weighted.Elliptic.Source.Tensor

/-!
# Geometric order-zero weighted norm

Lemma `st:fm016-2:weighted-source`. Both inequalities hold in
extended order for every measurable field. Finiteness of the
partition integral already implies square integrability in each
chart on all compact subsets. The scalar versions and the central
source-space identification are in `Source.Scalar`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg)

theorem weighted_source (a b : ℕ) (γ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {T : Tensor.Field X M a b}, MeasTensor T →
      ENNReal.ofReal c * A.geometric γ T ≤ A.tensorNorm 0 γ T ∧
      A.tensorNorm 0 γ T ≤ ENNReal.ofReal C * A.geometric γ T ∧
      (A.tensorNorm 0 γ T < ⊤ → LocalTensor 0 T) := by
  obtain ⟨C,hC,hc,h⟩ := A.tensor_comparison γ a b
  have hp : 0 < C := zero_lt_one.trans_le hC
  have ht := ENNReal.toReal_pos hp.ne' hc.ne
  refine ⟨C.toReal⁻¹,C.toReal,inv_pos.mpr ht,ht,fun {T} hT => ?_⟩
  rw [ENNReal.ofReal_inv_of_pos ht,ENNReal.ofReal_toReal hc.ne]
  refine ⟨(mul_le_mul_right (h hT).2 _).trans_eq ?_,(h hT).1,A.tensor_local γ hT⟩
  rw [← mul_assoc,ENNReal.inv_mul_cancel hp.ne' hc.ne,one_mul]

end Curvature.Weighted.Elliptic.AtlasData
