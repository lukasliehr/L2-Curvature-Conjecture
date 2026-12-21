import Curvature.Initial.GraphMeasures.Completion
import Curvature.Initial.GraphMeasures.Bounds
import Curvature.Initial.GraphMeasures.Inverse

/-!
# Product measures on the graph prefix

Lemma 53.12 (`st:fd067-1:graph-measures`). On an arbitrary increasing
graph with the stated metric, slope and lapse bounds, `Data.volume_map`
gives the density on the entire product. The boundary leaves have
zero volume even though the area and operator bounds hold there.
-/

open Filter MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.GraphMeasures.Data
open Parabolic.Graph
open Continuity (times box region a rho dV leaf)
open RicciCoordinates (form)

variable {b : ℝ} {g : Field} {f dt : Label → ℝ} (h : Data b g f dt)
include h

theorem ends :
    dV g (leaf (-2) f) = 0 ∧ dV g (leaf b f) = 0 :=
  ⟨h.leaf_zero (left_mem_Icc.mpr h.span.le),h.leaf_zero (right_mem_Icc.mpr h.span.le)⟩

theorem graph_measures :
    Measure.map (Φ f) (source b g f dt) = (dV g).restrict (region b f) ∧
    dV g (leaf (-2) f) = 0 ∧ dV g (leaf b f) = 0 ∧
    ∀ w ∈ box b, (∀ v, 1/2 * ‖v‖^2 ≤ form (Parabolic.Graph.metric g f w) v v ∧
      form (Parabolic.Graph.metric g f w) v v ≤ 4 * ‖v‖^2) ∧
      (1/2 ≤ rho g f w ∧ rho g f w ≤ 4) ∧
      (3/4 ≤ a g f dt w ∧ a g f dt w ≤ 5/4) ∧ ‖DY b f w‖ ≤ 4 :=
  ⟨h.volume_map,h.ends.1,h.ends.2,fun w hw =>
    ⟨h.metric_bounds w hw,h.rho_bounds w hw,h.lapse w hw,h.op_bound w hw⟩⟩

end Curvature.Initial.GraphMeasures.Data
