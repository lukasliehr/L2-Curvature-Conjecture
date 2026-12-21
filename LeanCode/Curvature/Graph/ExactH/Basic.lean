import Curvature.Graph.WeakCoordinates.Basic
import Curvature.Einstein.Spacetime
import Curvature.Geometry.RicciCoordinates.Basic
import Curvature.Geometry.Christoffel

/-!
# Direct graph equation

For `st:graph-a:exact-H` use the real and spatial coordinates of
the model, and the actual Fréchet derivatives of the height.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

abbrev Slope := X →L[ℝ] ℝ
abbrev Hess := X →L[ℝ] Slope
abbrev MetricField := Einstein.X → Chart.Form Einstein.X

def directE (p : Slope) (i : Fin 3) : Einstein.X := Einstein.spacetime (p (axis i),axis i)

def directH (G : MetricField) (x : X) (z : ℝ) (p : Slope) : RicciCoordinates.Mat 3 :=
  Matrix.of fun i j => G (Einstein.point z x) (directE p i) (directE p j)

def conormal (p : Slope) (u : Einstein.X) : ℝ := u 0 - p (Einstein.spacePart u)

def directEquation (G : MetricField) (f : X → ℝ) (x : X) : Prop :=
  let p := fderiv ℝ f x
  (∑ i, ∑ j, (directH G x (f x) p)⁻¹ i j *
    (fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) +
      conormal p (Chart.christoffel G (Einstein.point (f x) x) (directE p i) (directE p j)))) = 0

end Curvature.Graph
