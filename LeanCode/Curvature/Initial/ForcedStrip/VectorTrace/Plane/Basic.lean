import Curvature.Parabolic.GraphSetting.Coordinates

/-!
# Ordered horizontal partials

Proposition 49.20, `st:initial-angular:vector-trace-prop`. The first
index is the outer derivative. The Laplacian uses the Euclidean
coordinate trace in the horizontal plane.
-/

noncomputable section
namespace Curvature.Initial.ForcedStrip.VectorTrace
open Parabolic.Graph (Plane)
open Sobolev (axis)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def partial₂ (i j : Fin 2) (f : Plane → E) (y : Plane) :=
  fderiv ℝ (fun x => fderiv ℝ f x (axis j)) y (axis i)

def laplacian (f : Plane → E) (y : Plane) := ∑ i, partial₂ i i f y

end Curvature.Initial.ForcedStrip.VectorTrace
