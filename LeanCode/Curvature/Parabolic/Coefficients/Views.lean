import Curvature.Parabolic.Coefficients.Along

/-!
# Spatial coefficients on the graph path

Proposition `sc:parabolic:geometric-reduction`. Coefficients use the
path on the entire closed time interval. The identity for the resulting
square integrable field holds almost everywhere in the open interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff
noncomputable section

namespace Curvature.Parabolic.Coefficients
open Energy (μ Times Square realZero)
open Composition (X Z)
open Sobolev (Hs)
open Sobolev.Product (H4)
local notation "rep" => Hs.realRepresentative
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 30000
set_option maxHeartbeats 95000
attribute [local instance 2000] HeatInverse.normedZero

variable {a : Domain → Mat} {b : Domain → ℝ} {y₀ : X} {r T : ℝ} {hT : 0 < T}

private def mapPath {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (p : C(Times T,E)) : C(Times T,F) :=
  L.compLeftContinuous ℝ (Times T) p

private theorem mapPath_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (p : C(Times T,E)) (t : Times T) :
    mapPath L p t = L (p t) := rfl

namespace Data

def aPath (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2) :
    C(Times T,H4 Mat) :=
  mapPath matrixH (h.pairPath v w)

def bPath (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2) :
    C(Times T,H 4) :=
  mapPath scalarH (h.pairPath v w)

theorem aPath_eq (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2) (t : Times T) :
    h.aPath v w t = matrixH (h.pairPath v w t) :=
  mapPath_apply matrixH (h.pairPath v w) t

theorem bPath_eq (h : Data a b y₀ r) (v : H 6) (w : realZero hT 4 2) (t : Times T) :
    h.bPath v w t = scalarH (h.pairPath v w t) :=
  mapPath_apply scalarH (h.pairPath v w) t

end Data
end Curvature.Parabolic.Coefficients
