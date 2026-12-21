import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Basic
import Curvature.Initial.ForcedStrip.Levels.Joint

/-!
# The intrinsic second derivative in the horizontal frame

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). Express
the horizontal differential as a linear map on the parameter plane.
Derivatives of a varying second argument cancel against the leaf
connection term. This also proves bilinearity of the definition
using projected Cartesian vectors, with both caps included.
-/

open Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane horizontal)
open RicciCoordinates (field)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (F : Phase) (g : Field) (w : Sphere) (V : Ambient → Ambient)

/-- The ambient covariant derivative evaluated on a graph tangent. -/
def horizontalD (s : ℝ) (y : Plane) : Plane →L[ℝ] Ambient :=
  (F.vectorDCLM g w (F.X w (s,y)) V).comp (F.push w s y)

def horizontalDD (s : ℝ) (y : Plane) : Plane →L[ℝ] Plane →L[ℝ] Ambient :=
  let A := horizontalD F g w V s y
  let Γ := Chart.christoffel (field g) (F.X w (s,y))
  let C := ContinuousLinearMap.compL ℝ Plane Plane Ambient A
  fderiv ℝ (horizontalD F g w V s) y + Γ.bilinearComp (F.push w s y) A -
    C.comp (F.leafConnection g w s y)

theorem horizontalDD_apply (s : ℝ) (y a b : Plane) :
    horizontalDD F g w V s y a b =
      fderiv ℝ (horizontalD F g w V s) y a b +
        Chart.christoffel (field g) (F.X w (s,y)) (F.push w s y a) (horizontalD F g w V s y b) -
        horizontalD F g w V s y (F.leafConnection g w s y a b) := rfl

variable {F g w V} {P : Types} {CL ε : ℝ} {k : Field} (H : Datum P CL ε g k F)
    (hV : Regular (F.S w) V) {s : ℝ} (hs : s ∈ Continuity.times 2)

include H hV

theorem smooth_vectorDCLM :
    ContDiffOn ℝ ∞ (fun x => F.vectorDCLM g w x V) (F.S w) := by
  have hc := (H.ambient.joint_connection F).restrict w
  have ht := (Chart.flipOp (E := Ambient) (F := Ambient)).contDiff.comp_contDiffOn hc.smooth
  exact (hV.differential (F.unique w)).smooth.add (ht.clm_apply hV.smooth)

theorem smooth_fixedDP (v : Ambient) :
    ContDiffOn ℝ ∞ (fun x => F.vectorDP g w V x v) (F.S w) :=
  (smooth_vectorDCLM H hV).clm_apply ((H.inverse.joint_projection H.ambient v).restrict w).smooth

include hs

theorem smooth_horizontalD : ContDiff ℝ ∞ (horizontalD F g w V s) :=
  (smooth_slice (smooth_vectorDCLM H hV) hs).clm_comp
    ((F.chart w hs).1.fderiv_right (m := ∞) (by simp))

theorem vectorPP_eq (y : Plane) (u v : Ambient) :
    F.vectorPP g w V (F.X w (s,y)) u v = horizontalDD F g w V s y
      (F.foot w (F.projection g w (F.X w (s,y)) u))
      (F.foot w (F.projection g w (F.X w (s,y)) v)) := by
  let a := F.foot w (F.projection g w (F.X w (s,y)) u)
  let W := fun z => F.foot w (F.projection g w (F.X w (s,z)) v)
  let A := horizontalD F g w V s
  have hW : ContDiff ℝ ∞ W :=
    (EntireGraph.foot_smooth _).comp
      (smooth_slice ((H.inverse.joint_projection H.ambient v).restrict w).smooth hs)
  have hA : ContDiff ℝ ∞ A := smooth_horizontalD H hV hs
  have hm (z : Plane) : (s,z) ∈ Continuity.box 2 := ⟨hs,trivial⟩
  have hh (z : Plane) (r : Ambient) : F.push w s z
      (F.foot w (F.projection g w (F.X w (s,z)) r)) = F.projection g w (F.X w (s,z)) r := by
    have he := F.push_foot w H.inverse (F.mem w (hm z)) _
      (F.projected_tangent w H.ambient.data.positive H.inverse (F.mem w (hm z)) r)
    rw [F.u_X w (hm z),F.foot_X] at he
    exact he
  have he : (fun z => F.vectorDP g w V (F.X w (s,z)) v) = (fun z => A z (W z)) := by
    funext z
    change F.vectorD g w V _ _ = F.vectorD g w V _ (F.push w s z (W z))
    rw [show F.push w s z (W z) = _ from hh z v]
  have hd := derivative_slice (smooth_fixedDP H hV v) hs y a
  rw [he,fderiv_clm_apply (hA.differentiable (by simp) y)
    (hW.differentiable (by simp) y),_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,show F.push w s y a = _ from hh y u] at hd
  rw [Phase.vectorPP,Phase.tangentD,F.u_X w (hm y),F.foot_X,Phase.D,Chart.vectorDeriv]
  change fderivWithin ℝ (fun z => F.vectorDP g w V z v) (F.S w) (F.X w (s,y))
      (F.projection g w (F.X w (s,y)) u) +
    Chart.christoffel (field g) (F.X w (s,y)) (F.projection g w (F.X w (s,y)) u)
      (F.vectorDP g w V (F.X w (s,y)) v) -
    A y (fderiv ℝ W y a + F.leafConnection g w s y a (W y)) =
    horizontalDD F g w V s y a (W y)
  rw [← hd,show F.vectorDP g w V (F.X w (s,y)) v = A y (W y) from congrFun he y,
    map_add,horizontalDD_apply,show F.push w s y a = _ from hh y u]
  unfold A
  abel

omit hs in
theorem vectorPP_bilinear {x : Ambient} (hx : x ∈ F.S w) :
    ∃ A : Ambient →L[ℝ] Ambient →L[ℝ] Ambient, ∀ u v, A u v = F.vectorPP g w V x u v := by
  obtain ⟨⟨s,y⟩,hz,rfl⟩ := hx
  let L := (horizontal ∘L euclideanOperator (F.Q w)ᵀ).comp
    (F.projectionCLM g w (F.X w (s,y)))
  exact ⟨(horizontalDD F g w V s y).bilinearComp L L,fun u v =>
    (vectorPP_eq H hV hz.1 y u v).symm⟩

theorem secondArray_intrinsic (i j : Fin 2) (y : Plane) :
    secondArray F g w V s i j y =
      F.vectorPP g w V (F.X w (s,y)) (column F w s i y) (column F w s j y) +
      F.vectorD g w V (F.X w (s,y))
        (F.push w s y (F.leafConnection g w s y (axis i) (axis j))) := by
  have hx : F.X w (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
  have hp (i) := F.projection_fixed w H.ambient.data.positive H.inverse hx _
    (column_tangent H.inverse hs i y)
  have hd : fderiv ℝ (U F g w V s j) y (axis i) =
      fderiv ℝ (horizontalD F g w V s) y (axis i) (axis j) :=
    DFunLike.congr_fun (Chart.hasFDerivAt_eval
      ((smooth_horizontalD H hV hs).differentiable (by simp) y).hasFDerivAt (axis j)).fderiv _
  rw [secondArray,hd,vectorPP_eq H hV hs,hp,hp,column,column,
    F.foot_push w hs,F.foot_push w hs,horizontalDD_apply]
  exact (sub_add_cancel _ _).symm

end Curvature.Initial.ForcedStrip.VectorTrace
