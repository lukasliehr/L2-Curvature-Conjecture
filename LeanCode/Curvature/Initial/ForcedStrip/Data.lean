import Curvature.Initial.Annulus.Auxiliary.Basic

/-!
# Ambient assumptions for the angular estimates

Part 8, `st:initial-angular:setting` (S1). The global order-two
norm counts both mixed derivative orders. The four suprema of
the scalar, one-form and covariant derivative lengths are separate.
No choice of a frame varying with the direction is required.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip

open Parabolic.Graph (Field Ambient)
open Continuity (orderedNorm geometricNorm)
open Annulus (E J dELength jLength covJLength)
open Extension.Classical (metricTrace)

/-- Sum of the four individual suprema. All four pointwise norms
are nonnegative in the fixed ambient metric. -/
def geometricC1 (g k : Field) : ℝ≥0∞ :=
  (⨆ x, ENNReal.ofReal |E g k x|) + (⨆ x, ENNReal.ofReal (dELength g k x)) +
  (⨆ x, ENNReal.ofReal (jLength g k x)) + (⨆ x, ENNReal.ofReal (covJLength g k x))

structure S1 (CL ε : ℝ) (g k : Field) : Prop where
  constant : 1 ≤ CL
  positive : 0 < ε
  unit : ε ≤ 1
  data : Parabolic.Graph.Data 1 g k
  exterior : ∀ x : Ambient, 1 ≤ ‖x‖ → g x = 1 ∧ k x = 0
  trace_zero : ∀ x, metricTrace g k x = 0
  elliptic : ∀ x v : Ambient, (1/2:ℝ) * ‖v‖^2 ≤ RicciCoordinates.form (g x) v v ∧
    RicciCoordinates.form (g x) v v ≤ 2 * ‖v‖^2
  size : orderedNorm g + geometricNorm g k ≤ ENNReal.ofReal (CL * ε)
  compact : ∃ A : Set Ambient, IsCompact A ∧ A ⊆ closedBall 0 1 ∧
    volume A ≤ ENNReal.ofReal CL ∧ tsupport (E g k) ∪ tsupport (J g k) ⊆ A
  defects : geometricC1 g k ≤ ENNReal.ofReal (CL * ε)

end Curvature.Initial.ForcedStrip
