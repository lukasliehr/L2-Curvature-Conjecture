import Curvature.Initial.ForcedStrip.VectorTrace.Basic
import Curvature.Initial.ForcedStrip.VectorTrace.Plane.Basic

/-!
# The common second derivative array on a graph slice

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). All
horizontal derivatives below are at a fixed level. In particular
the definition at either cap uses the same horizontal differential
as at an interior level.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (field)
open Sobolev (axis)

variable (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)

def column (s : ℝ) (i : Fin 2) (y : Plane) := F.push w s y (axis i)

def R (c : Ambient) (s : ℝ) (i j : Fin 2) :=
  partial₂ i j (fun y => V (F.X w (s,y)) - c)

def U (s : ℝ) (j : Fin 2) (y : Plane) :=
  F.vectorD g w V (F.X w (s,y)) (column F w s j y)

def L (s : ℝ) (i j : Fin 2) (y : Plane) :=
  fderiv ℝ (column F w s j) y (axis i) +
    Chart.christoffel (field g) (F.X w (s,y)) (column F w s i y) (column F w s j y)

def secondArray (s : ℝ) (i j : Fin 2) (y : Plane) :=
  fderiv ℝ (U F g w V s j) y (axis i) +
    Chart.christoffel (field g) (F.X w (s,y)) (column F w s i y) (U F g w V s j y)

variable {F w V} {s : ℝ} {y : Plane}

theorem column_tangent (h : S2 F) (hs : s ∈ Continuity.times 2) (i : Fin 2) (y : Plane) :
    F.du w (F.X w (s,y)) (column F w s i y) = 0 :=
  F.push_du w h hs y _

theorem smooth_column (F : Phase) (w : Sphere) (hs : s ∈ Continuity.times 2) (j : Fin 2) :
    ContDiff ℝ ∞ (column F w s j) :=
  ((F.chart w hs).1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Ambient → E} (h : ContDiffOn ℝ ∞ A (F.S w)) (hs : s ∈ Continuity.times 2) :
    ContDiff ℝ ∞ (fun y => A (F.X w (s,y))) :=
  contDiffOn_univ.mp (h.comp (F.chart w hs).1.contDiffOn
    (fun _ _ => F.mem w ⟨hs,trivial⟩))

theorem derivative_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Ambient → E} (h : ContDiffOn ℝ ∞ A (F.S w)) (hs : s ∈ Continuity.times 2)
    (y v : Plane) :
    fderiv ℝ (fun z => A (F.X w (s,z))) y v =
      fderivWithin ℝ A (F.S w) (F.X w (s,y)) (F.push w s y v) := by
  have hx : F.X w (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
  have ha := (h.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hh := ((F.chart w hs).1.differentiable (by simp) y).hasFDerivAt
  exact DFunLike.congr_fun (ha.comp_hasFDerivAt y hh
    (.of_forall fun _ => F.mem w ⟨hs,trivial⟩)).fderiv v

end Curvature.Initial.ForcedStrip.VectorTrace
