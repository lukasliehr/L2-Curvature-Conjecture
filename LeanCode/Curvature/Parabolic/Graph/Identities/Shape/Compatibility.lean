import Curvature.Initial.Local.Spatial
import Curvature.Geometry.AlongMap.Model

/-!
# Metric differentiation on a graph slice

Lemma 20.16(a), `st:parabolic:graph-identities`. Use the coordinate
metric compatibility rule along the graph map and the identification
of the matrix connection with its chart Christoffel operator.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph
open RicciCoordinates (form field Metric₂)
open Sobolev (axis)
open AlongMap (part coordinateD of_contDiffAt coordinates_compatible)

variable {J : Set ℝ} {f : Label → ℝ} {g : Field} {t : ℝ}

def tangent (f : Label → ℝ) (j : Fin 2) (w : Label) := X (slope f w) j

namespace SpatialRegular

variable (h : SpatialRegular J f)
include h

theorem contDiff_tangent (ht : t ∈ J) (j : Fin 2) :
    ContDiff ℝ 1 (fun y => tangent f j (t,y)) :=
  pointMap.contDiff.comp (contDiff_const.prodMk (h.contDiff_partial ht j))

theorem spatial_tangent {w : Label} (hw : w ∈ strip J) (i j : Fin 2) :
    spatial i (tangent f j) w = point 0 (hessian f w i j) := by
  have hd := h.second i j w hw
  unfold HasLineDerivAt at hd
  have he : HasLineDerivAt ℝ (fun y => tangent f j (w.1,y))
      (point 0 (hessian f w i j)) w.2 (axis i) :=
    pointMap.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) (axis j)).prodMk hd)
  exact he.lineDeriv

variable (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef)
include hg hp

theorem metric_line (ht : t ∈ J) (y : Plane) (i : Fin 2) {V Y : Label → Ambient}
    (hV : ContDiff ℝ 1 (fun x => V (t,x))) (hY : ContDiff ℝ 1 (fun x => Y (t,x))) :
    HasLineDerivAt ℝ (fun x => form (g (Φ f (t,x))) (V (t,x)) (Y (t,x)))
      (form (g (Φ f (t,y))) (nabla g f i V (t,y)) (Y (t,y)) +
       form (g (Φ f (t,y))) (V (t,y)) (nabla g f i Y (t,y))) y (axis i) := by
  have hM : Metric₂ g univ :=
    ⟨isOpen_univ,(hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn,
      fun x _ => Matrix.isHermitian_iff_isSymm.mp (hp x).isHermitian,
      fun x _ => (hp x).det_pos.ne'⟩
  let H (x : Plane) := Φ f (t,x)
  have he (Z : Label → Ambient) : nabla g f i Z (t,y) =
      coordinateD (Chart.christoffel (field g)) H (axis i) (fun x => Z (t,x)) y := by
    have hh : part (axis i) H y = X (slope f (t,y)) i := h.spatial_Φ ht y i
    rw [nabla,coordinateD,hh,connection_eq_christoffel hM hg.contDiffOn (mem_univ _)]
    rfl
  rw [he,he]
  exact coordinates_compatible (H := H) (V := fun x => V (t,x)) (W := fun x => Y (t,x))
    (RicciCoordinates.chart_metric hM hg.contDiffOn) (mem_univ _)
    (of_contDiffAt _ (h.contDiff_graph ht).contDiffAt)
    (of_contDiffAt _ hV.contDiffAt) (of_contDiffAt _ hY.contDiffAt)

end SpatialRegular
end Curvature.Parabolic.Graph
