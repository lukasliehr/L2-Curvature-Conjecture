import Curvature.Graph.CoefficientFormula.Generic
import Curvature.Graph.Strip

/-!
# Arrays on a maximal graph in labels

In `st:a15-induced:persistence`, take the second form in label
coordinates. The curvature jets retain every spacetime slot.
All ambient derivatives precede evaluation on the graph.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Intrinsic
open Sobolev (axis)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (metric matrix path maximum)
open Labels (patch working extended)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type*} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z)

def ambient (f : X → ℝ) (j : ℕ) (x : X) :
    EuclideanSpace ℝ ((Fin (4+j)) → Fin 4) :=
  WithLp.toLp 2 fun a => Chart.curvatureJet (metric O α i) j
    (path O α i (f x,x)) (axis ∘ a)

def second (f : X → ℝ) (x : X) : FormArray :=
  secondForm (metric O α i) (path O α i) (f x,x) (fderiv ℝ f x)
    (fderiv ℝ (fderiv ℝ f) x)

theorem ambient_apply (f : X → ℝ) (j : ℕ) (x : X) (a : Fin (4+j) → Fin 4) :
    ambient O α i f j x a =
      Chart.curvatureJet (metric O α i) j (path O α i (f x,x)) (axis ∘ a) := rfl

theorem second_apply (f : X → ℝ) (x : X) (a b : Fin 3) :
    second O α i f x (a,b) =
      metric O α i (path O α i (f x,x))
        (normal (metric O α i) (path O α i) (f x,x) (fderiv ℝ f x))
        (secondJet (metric O α i) (path O α i) (f x,x) (fderiv ℝ f x)
          (fderiv ℝ (fderiv ℝ f) x) a b) := rfl

end Curvature.Graph.Intrinsic
