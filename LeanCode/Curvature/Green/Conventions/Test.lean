import Curvature.Hilbert.ManifoldEnergy.Tests

/-!
# Scalar tests on an open subset

For `st:green:conventions` (1), the support condition is relative to
the open subset. Values of the chosen function off that set play no role.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

def Test (O : Set M) (k : ℕ∞ω) (ψ : M → ℝ) : Prop :=
  ContMDiffOn I R k ψ O ∧ HasCompactSupport (O.restrict ψ)

end Curvature.Green
