import Curvature.Initial.Coercivity.Setting

/-!
# Uniform estimates in closed cap coordinates

For `st:fg084-1:cap-increments`, take ordinary Cartesian partials
on an open neighbourhood of each tested point, including points
of the boundary circle. The same constant bounds all components
of the two-jet in the orthonormal planar coordinate directions.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.Initial.CapIncrements
open CapArea (Plane)
open Coercivity (velocity)
open Sobolev (axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Bound (R C : ℝ) (u : Plane → E) : Prop where
  smooth : ∀ z ∈ closedBall (0:Plane) R, ContDiffAt ℝ ∞ u z
  value : ∀ z ∈ closedBall (0:Plane) R, ‖u z‖ ≤ C
  first : ∀ z ∈ closedBall (0:Plane) R, ∀ i : Fin 2, ‖velocity u (axis i) z‖ ≤ C
  second : ∀ z ∈ closedBall (0:Plane) R, ∀ i j : Fin 2,
    ‖velocity (velocity u (axis j)) (axis i) z‖ ≤ C

end Curvature.Initial.CapIncrements
