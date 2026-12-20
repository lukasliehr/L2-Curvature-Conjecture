import Curvature.Harmonic.Chart
import Curvature.Harmonic.FixedChart.Basic

/-!
# Scalar estimates on a transition domain

`st:fd019-2:atlas`. We can discard a single finite initial segment to
work with smooth fields on the full overlap. The ordered derivatives
use the same lists as the classical Sobolev representatives.
-/

open Filter MeasureTheory
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition
open FixedChart (MetricField Strong)
open RicciCoordinates (Mat part)

abbrev Scalar := X → ℝ

/-- All the listed derivative norms converge to zero. -/
def Small (U : Set X) (m : ℕ) (u : ℕ → Scalar) : Prop :=
  ∀ l : List (Fin 3), l.length ≤ m →
    Strong (volume.restrict U) 2 (fun n => Sobolev.directional (l.map Sobolev.axis) (u n)) 0

def principal (A : MetricField) (u : Scalar) (x : X) : ℝ :=
  ∑ i, ∑ j, A x i j * part i (part j u) x

end Curvature.Harmonic.Transition
