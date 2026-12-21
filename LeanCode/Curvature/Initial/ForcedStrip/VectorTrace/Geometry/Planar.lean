import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Basic

/-!
# Planar Hessian and the three Christoffel product terms

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Differentiating
the Cartesian components on a fixed slice removes the constant remainder.
The derivative of the connection itself is the ambient differential
applied to the first graph column.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (field)
open Sobolev (axis)

variable {P : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} (H : Datum P CL ε g k F) (hV : Regular (F.S w) V)
    {s : ℝ} (hs : s ∈ Continuity.times 2)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def connectionTerm (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)
    (s : ℝ) (j : Fin 2) (y : Plane) :=
  Chart.christoffel (field g) (F.X w (s,y)) (column F w s j y) (V (F.X w (s,y)))

include hV hs

theorem U_eq (g : Field) (c : Ambient) (j : Fin 2) :
    U F g w V s j = fun y =>
      fderiv ℝ (fun z => V (F.X w (s,z)) - c) y (axis j) + connectionTerm F g w V s j y := by
  funext y
  rw [fderiv_sub_const,derivative_slice hV.smooth hs]
  rfl

include H

theorem smooth_connectionTerm (j : Fin 2) :
    ContDiff ℝ ∞ (connectionTerm F g w V s j) :=
  ((smooth_slice ((H.ambient.joint_connection F).restrict w).smooth hs).clm_apply
    (smooth_column F w hs j)).clm_apply (smooth_slice hV.smooth hs)

theorem connectionTerm_deriv (i j : Fin 2) (y : Plane) :
    fderiv ℝ (connectionTerm F g w V s j) y (axis i) =
      fderiv ℝ (Chart.christoffel (field g)) (F.X w (s,y))
        (column F w s i y) (column F w s j y) (V (F.X w (s,y))) +
      Chart.christoffel (field g) (F.X w (s,y))
        (fderiv ℝ (column F w s j) y (axis i)) (V (F.X w (s,y))) +
      Chart.christoffel (field g) (F.X w (s,y)) (column F w s j y)
        (fderivWithin ℝ V (F.S w) (F.X w (s,y)) (column F w s i y)) := by
  have hc := (contDiffOn_univ.mp (Local.of_radius H.ambient.data).patch.chart.smooth_christoffel
    ).differentiable (by simp) (F.X w (s,y))
  have hg := hc.hasFDerivAt.comp y ((F.chart w hs).1.differentiable (by simp) y).hasFDerivAt
  have hj := ((smooth_column F w hs j).differentiable (by simp) y).hasFDerivAt
  have hv := ((smooth_slice hV.smooth hs).differentiable (by simp) y).hasFDerivAt
  have hd := DFunLike.congr_fun ((hg.clm_apply hj).clm_apply hv).fderiv (axis i)
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,derivative_slice hV.smooth hs] at hd
  refine hd.trans ?_
  unfold column Phase.push
  abel

theorem secondArray_planar (c : Ambient) (i j : Fin 2) (y : Plane) :
    secondArray F g w V s i j y = R F w V c s i j y +
      (fderiv ℝ (Chart.christoffel (field g)) (F.X w (s,y))
        (column F w s i y) (column F w s j y) (V (F.X w (s,y))) +
      Chart.christoffel (field g) (F.X w (s,y))
        (fderiv ℝ (column F w s j) y (axis i)) (V (F.X w (s,y))) +
      Chart.christoffel (field g) (F.X w (s,y)) (column F w s j y)
        (fderivWithin ℝ V (F.S w) (F.X w (s,y)) (column F w s i y))) +
      Chart.christoffel (field g) (F.X w (s,y)) (column F w s i y) (U F g w V s j y) := by
  have ha : ContDiff ℝ ∞ (fun z => V (F.X w (s,z)) - c) :=
    (smooth_slice hV.smooth hs).sub contDiff_const
  have hd := ((ha.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := axis j))).differentiable (by simp) y
  have hc := (smooth_connectionTerm H hV hs j).differentiable (by simp) y
  rw [secondArray,← connectionTerm_deriv H hV hs]
  apply congrArg (· + Chart.christoffel (field g) (F.X w (s,y)) (column F w s i y)
      (U F g w V s j y))
  rw [U_eq hV hs g c j]
  exact DFunLike.congr_fun (hd.hasFDerivAt.add hc.hasFDerivAt).fderiv (axis i)

end Curvature.Initial.ForcedStrip.VectorTrace
