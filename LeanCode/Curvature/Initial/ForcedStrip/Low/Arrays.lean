import Curvature.Initial.ForcedStrip.Norms.Basic
import Curvature.Initial.ForcedStrip.Geometry.Tensor
import Curvature.Sobolev.ThreeSmooth

/-!
# Cartesian arrays for the low strip bounds

Items (L4) and (L5) of `st:initial-angular:setting`. The symbols
of the ambient connection use the fixed Cartesian axes and
Euclidean length. The covariant tensor k uses metric length for Lebesgue
norms and a sum over all Cartesian components for the half order.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Low

open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Γ grad)
open Norms (leafLp timeSup components componentsH magnitude stripLp intersection)

abbrev Symbols := EuclideanSpace ℝ (Fin 3 × Fin 3 × Fin 3)

def symbols (g : Field) (x : Ambient) : Symbols :=
  WithLp.toLp 2 fun i => Γ g i.1 i.2.1 i.2.2 x

theorem symbols_apply (g : Field) (x : Ambient) (i j k : Fin 3) :
    symbols g x (i,j,k) = Γ g i j k x := rfl

def symbolLength (g : Field) (x : Ambient) := ‖symbols g x‖

def symbolH1 (g : Field) :=
  (eLpNorm (symbols g) 2 volume ^ 2 +
    eLpNorm (Sobolev.classicalGradient (symbols g)) 2 volume ^ 2) ^ (1/2 : ℝ)

def connectionSize (F : Phase) (g : Field) (w : Sphere) :=
  symbolH1 g + eLpNorm (symbols g) 4 volume +
    timeSup (fun s => leafLp F g w s 2 (symbolLength g) + leafLp F g w s 4 (symbolLength g))

def metricDerivative (F : Phase) (g : Field) (w : Sphere) (s : ℝ) (y : Plane) :=
  √(∑ i, ‖grad (F.gamma g w s) y i‖ ^ 2)

def metricDerivativeSize (F : Phase) (g : Field) (w : Sphere) (s : ℝ) :=
  intersection (eLpNorm (metricDerivative F g w s) 2 volume)
    (eLpNorm (metricDerivative F g w s) 4 volume)

def kArray (k : Field) (x : Ambient) : AmbientTensor 0 2 :=
  WithLp.toLp 2 fun I => k x (I.2 0) (I.2 1)

theorem kArray_apply (k : Field) (x : Ambient) (I : Slot 0 2) :
    kArray k x I = k x (I.2 0) (I.2 1) := rfl

def secondSize (F : Phase) (g k : Field) (w : Sphere) :=
  stripLp F g w 4 (magnitude g (kArray k)) +
    timeSup (fun s => componentsH F w s (1/2) (components (kArray k)) +
      leafLp F g w s 4 (magnitude g (kArray k)))

end Curvature.Initial.ForcedStrip.Low
