import Curvature.Parabolic.Continuation.Parameters.Basic
import Curvature.Parabolic.Coefficients.Time

/-!
# Incoming parameter data at the graph threshold

Definition 21.17 (`st:fd023-1:parameter-data`). This fixes exactly
the tolerance used by the local contraction estimate and evaluates
the threshold uniformly over the open parameter set.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane Ambient Field Label strip slope)
open Sobolev (L2Class Hs MultiIndex axis)

open Coefficients (δ₀ δ₀_pos δ₀_le_half)

abbrev Parameters (d : ℕ) := ParametersAt δ₀ d

def ε₀ : ℝ := Graph.epsilon δ₀

theorem ε₀_pos : 0 < ε₀ := Graph.epsilon_pos δ₀_pos
theorem ε₀_le : ε₀ ≤ 1/8 := Graph.epsilon_le _
theorem ε₀_small : ε₀ ≤ δ₀/8 := Graph.epsilon_small δ₀_pos

variable {d : ℕ} (p : Parameters d)

theorem data_small (l : p.Λ) : Graph.deviation (p.g l) ≤ ε₀ := p.small l l.property

theorem slope_small (l : p.Λ) {w : Label} (hw : w ∈ strip p.interval) :
    ‖slope (p.f l) w‖ ≤ ε₀ := p.slope_bound l w hw

theorem leading_small (l : p.Λ) {w : Label} (hw : w ∈ strip p.interval) :
    ‖Graph.leading (p.g l) 0 w.1 w.2 (p.r l w) (slope (p.f l) w)‖ ≤ 3*δ₀/4 := by
  refine (p.data l l.property).toData.leading_small δ₀_pos (data_small p l) ?_ _ _ _ _
  exact (slope_small p l hw).trans (le_mul_of_one_le_left ε₀_pos.le (by norm_num))

end Curvature.Parabolic.Continuation
