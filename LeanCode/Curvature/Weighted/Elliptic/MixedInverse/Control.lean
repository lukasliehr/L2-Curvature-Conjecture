import Curvature.Weighted.Elliptic.MixedInverse.Spaces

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
    (A : AtlasData hg) {δ γ : ℝ} {V : M → ℝ} {H : ℝ≥0∞}

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def GraphEstimate (V : M → ℝ) (δ : ℝ) (H : ℝ≥0∞) : Prop :=
  ∀ {u : M → ℝ}, A.MemScalar 2 δ u →
    A.fourth u ≤ H * (eLpNorm (operator hg V u) 4 A.μ + A.scalarNorm 2 δ u) ∧
      eLpNorm (operator hg V u) 4 A.μ ≤ H * (A.fourth u + A.scalarNorm 2 δ u)

theorem graph_extras (h : A.GraphEstimate V δ H)
    (x : A.Space 2 δ) (y : A.Space 0 γ)
    (he : A.repr y =ᵐ[A.μ] operator hg V (A.repr x)) :
    A.fourth (A.repr x) ≤ H * (eLpNorm (A.repr y) 4 A.μ + ‖x‖ₑ) ∧
      eLpNorm (A.repr y) 4 A.μ ≤ H * (A.fourth (A.repr x) + ‖x‖ₑ) := by
  rw [A.norm_eq x,eLpNorm_congr_ae he]
  exact h (A.mem_repr le_rfl x)

theorem majorize_enorm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : E} {y : F} {C : ℝ} (hc : 0 ≤ C) (h : ‖x‖ ≤ C * ‖y‖) :
    ‖x‖ₑ ≤ ENNReal.ofReal C * ‖y‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

end Curvature.Weighted.Elliptic.AtlasData
