import Curvature.Initial.Continuity.Continue.Estimate
import Curvature.Initial.Local.Maximal

/-!
# Preventing loss of an improved graph at finite time

Lemma 53.28 (`st:fd067-2:continue`). The fixed upper bound on the
duration is enough for the argument, with no lower bound needed
beyond nondegeneracy of the incoming maximal interval.
-/

open Filter MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.Continue
open Parabolic
open Parabolic.Graph (Field Label Plane Ambient q W weight slope strip)
open Parabolic.Continuation

variable {C e S : ℝ} {g k : Field}

theorem no_loss (h : InAxes C e g k) (he : 3*C*e ≤ Threshold.ε)
    (u : Incoming g k ↑S) (hS : S ≤ 2)
    (hs : ∀ w ∈ strip (Ico (-2) S), ‖slope u.solution.f w‖ ≤ Threshold.ε/2)
    (hv : ∀ w ∈ strip (Ico (-2) S), 7/8 ≤ u.solution.dt w / weight g u.solution.f w) :
    False :=
  obstruction h he u (Local.Maximal.restart h.local_data) hS hs hv

end Curvature.Initial.Continuity.Continue
