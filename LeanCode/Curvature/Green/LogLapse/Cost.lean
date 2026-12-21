import Curvature.Green.LogLapse.Local.Bounds
import Curvature.Green.LogLapse.Chart.Cost
import Curvature.Harmonic.PhysicalRadius

/-!
# Uniform coefficients for the logarithmic lapse

For `st:global-maximal:lapse-W2`, the radius and final coefficient use
only the two given real bounds. All chart, cutoff, source and tensor
choices are made after fixing these numbers.
-/

open Set
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (physicalRadius physicalRadius_pos)
open Harmonic.LimitNotation (ε₁ ε₁_pos)

/-- Sum of the five integral estimates in the test with the inner cutoff. -/
def testCost (A C : ℝ) : ℝ :=
  let B := energyCost A C
  let Z := secondNormCost C B
  let W := weightCost C C Z B
  let Wk := weightCost C C (secondNormCost C A) A
  let U := massCost C
  2 * (W^2 + B^2) + 2 * (Wk^2 + A^2) + (W^2 + A^2) +
    (2 * C) * (U^2 + B^2) + C * (U^2 + Z^2)

variable (K₀ : ℝ) {v : ℝ} (hv : 0 < v)

def logRadius (hv : 0 < v) : ℝ :=
  physicalRadius (11 * K₀) hv (show ε₁ ∈ Ioc (0:ℝ) ε₁ from ⟨ε₁_pos,le_rfl⟩) / 4

theorem logRadius_pos : 0 < logRadius K₀ hv :=
  div_pos (physicalRadius_pos _ _ _) (by norm_num)

def lapseCost (hv : 0 < v) : ℝ :=
  let C := chartCost (logRadius K₀ hv)
  max 1 (max (2 * energyCost (11*K₀) C) (testCost (11*K₀) C))

theorem one_le_lapseCost : 1 ≤ lapseCost K₀ hv := le_max_left _ _

end Curvature.Green.LogLapse
