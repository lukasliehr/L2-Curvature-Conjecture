import Curvature.Analysis.CalderonZygmund.Localization
import Curvature.Exterior.GraphGeometry.Metric

/-!
# Buffered maximal graphs

Definition 70.8 (`st:fd094-1:graph-input`). The graph fields are
formed from the actual inverse of the projected comparison map.
The inverse metric threshold is measured in the full Frobenius norm.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior

open Einstein (X SpatialVector point metric)
open Sobolev (axis classicalGradient)
open Elliptic.CZ.Localization (ε ε_pos)

def graphThreshold := min (ε 6 (1/2) 2) (ε 12 (1/2) 2)

theorem graphThreshold_pos : 0 < graphThreshold :=
  lt_min (ε_pos (by norm_num) _ _) (ε_pos (by norm_num) _ _)

variable {p : Parameters} {η τ M H : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C)

structure Buffered (H : ℝ) (Y : ℝ × SpatialVector → SpatialVector) : Prop where
  positive : 0 < H
  short : M * width f j < 1/32
  amplitude : f.amplitude j ≤ 1
  small : C 0 * f.amplitude j ≤ 1/8
  inverse : GraphInverse (width f j) d.projection Y
  unit : ∀ t ∈ Icc 0 (width f j), ∀ z ∈ ball (0:SpatialVector) (3/8),
    metric d.G (d.graph Y t z) (d.graphNormal Y t z) (d.graphNormal Y t z) = -1
  future : ∀ t ∈ Icc 0 (width f j), ∀ z ∈ ball (0:SpatialVector) (3/8),
    metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis 0) < 0
  orthogonal : ∀ t ∈ Icc 0 (width f j), ∀ z ∈ ball (0:SpatialVector) (3/8),
    ∀ v, metric d.G (d.graph Y t z) (d.graphNormal Y t z) (d.graphTangent Y t z v) = 0
  spacelike : ∀ t ∈ Icc 0 (width f j), ∀ z ∈ ball (0:SpatialVector) (3/8),
    (d.graphMetric Y t z).PosDef
  maximal : ∀ t ∈ Icc 0 (width f j), ∀ z ∈ ball (0:SpatialVector) (3/8),
    Einstein.ConstraintFields.trace (d.graphMetric Y t) (d.graphSecond Y t) z = 0
  height : ∀ t ∈ Icc 0 (width f j), ∀ z ∈ ball (0:SpatialVector) (3/8),
    |d.height Y t z - t| ≤ H * f.enlarged η j
  slope : ∀ t ∈ Icc 0 (width f j), ∀ z ∈ ball (0:SpatialVector) (3/8),
    ‖classicalGradient (d.height Y t) z‖ ≤ min (1/4) (H * (η + f.amplitude j))
  bounds : ∀ t ∈ Icc 0 (width f j), ∀ z ∈ ball (0:SpatialVector) (3/8),
    Weighted.TensorChange.Comparable (d.graphMetric Y t z) (1/2) 2
  close : ∀ t ∈ Icc 0 (width f j), ∀ z ∈ ball (0:SpatialVector) (3/8),
    ‖(d.graphMetric Y t z)⁻¹ - 1‖ ≤ graphThreshold

end Curvature.Exterior
