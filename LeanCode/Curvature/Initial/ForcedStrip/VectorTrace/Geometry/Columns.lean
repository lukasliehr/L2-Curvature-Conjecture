import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Basic
import Curvature.Initial.ForcedStrip.Levels.Connection

/-!
# Ambient and intrinsic derivatives of the graph columns

For Proposition 49.20 (`st:initial-angular:vector-trace-prop`) extend
a single column by horizontal projection. Its connection on this
leaf has constant coordinate argument, hence only the Christoffel
term remains after tangential projection.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (field form)
open Sobolev (axis)

variable {P : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum P CL ε g k F) {s : ℝ} (hs : s ∈ Continuity.times 2)

set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

include H hs

theorem L_split (i j : Fin 2) (y : Plane) :
    L F g w s i j y = F.push w s y (F.leafConnection g w s y (axis i) (axis j)) -
      F.theta g w (F.X w (s,y)) (column F w s i y) (column F w s j y) •
        F.N g w (F.X w (s,y)) := by
  let V := column F w s j ∘ F.foot w
  have hc : ContDiff ℝ ∞ V :=
    (smooth_column F w hs j).comp (EntireGraph.foot_smooth (F.Q w))
  have hr : Regular (F.S w) V :=
    fun _ _ => ⟨univ,V,isOpen_univ,mem_univ _,hc.contDiffOn,fun _ _ => rfl⟩
  have he (z : Plane) : V (F.X w (s,z)) = column F w s j z := by
    unfold V
    rw [Function.comp_apply,F.foot_X]
  have hx : (s,y) ∈ Continuity.box 2 := ⟨hs,trivial⟩
  have ht : ∀ z ∈ F.P w (F.u (F.X w (s,y),w)), F.du w z (V z) = 0 := by
    intro z hz
    have hu : F.u (z,w) = s := hz.2.trans (F.u_X w hx)
    have hv : F.X w (s,F.foot w z) = z := by rw [← hu]; exact F.X_labels w hz.1
    conv_lhs => rw [← hv,he]
    exact column_tangent H.inverse hs _ _
  have hh := H.tangent_connection (F.mem w hx) hr ht
    (column_tangent H.inverse hs i y)
  have he' : (fun z => V (F.X w (s,z))) = column F w s j := funext he
  have hd := derivative_slice hc.contDiffOn (F := F) (w := w) hs y (axis i)
  rw [he'] at hd
  have hf : (fun z => F.foot w (V (F.X w (s,z)))) = fun _ => axis j := by
    funext z
    rw [he,column,F.foot_push w hs]
  rw [Phase.vectorD,he,Phase.tangentD,F.projection_fixed w H.ambient.data.positive
    H.inverse (F.mem w hx) _ (column_tangent H.inverse hs i y),F.u_X w hx,F.foot_X] at hh
  simp only [hf,column,F.foot_push w hs,Phase.D,Chart.vectorDeriv,he y,fderiv_const_apply,
    zero_apply,zero_add] at hh
  rw [L,hd]
  exact hh

theorem L_normal (i j : Fin 2) (y : Plane) :
    form (g (F.X w (s,y))) (F.N g w (F.X w (s,y))) (L F g w s i j y) =
      -F.theta g w (F.X w (s,y)) (column F w s i y) (column F w s j y) := by
  have hx : F.X w (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
  rw [L_split H hs,map_sub,map_smul,smul_eq_mul,H.inverse.unit H.ambient.data.positive w hx,
    Phase.N,map_smul,smul_apply,smul_eq_mul,H.inverse.musical H.ambient.data.positive w hx,
    F.push_du w H.inverse hs,mul_zero,zero_sub,mul_one]

theorem leafConnection_push (i j : Fin 2) (y : Plane) :
    F.push w s y (F.leafConnection g w s y (axis i) (axis j)) =
      F.projection g w (F.X w (s,y)) (L F g w s i j y) := by
  rw [Phase.projection,RicciCoordinates.form_symm
    (H.ambient.data.metric_symm _) (L F g w s i j y),L_normal H hs,
    L_split H hs,neg_smul,sub_neg_eq_add,sub_add_cancel]

end Curvature.Initial.ForcedStrip.VectorTrace
