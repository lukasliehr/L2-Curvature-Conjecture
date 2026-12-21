import Curvature.Initial.Local.Rotation.Basic
import Curvature.Geometry.ChartChange
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Orthogonal changes of the Cartesian connection

Definition 45.1(A2) (`st:initial-cont:setting`). The Hessian of
the change of coordinates vanishes. The full pullback also gives
curvature transport. No sign of the determinant is prescribed.
-/

open Matrix Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Rotation

open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat field)
open Sobolev (axis)
open Local (rotate iso iso_apply form_rotate rotate_positive rotate_smooth)

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1) {g : Field}

include hQ in
theorem sum_sq (T : Ambient →L[ℝ] ℝ) :
    (∑ i, T (euclideanOperator Q (axis i)) ^ 2) = ∑ i, T (axis i) ^ 2 := by
  let v := (InnerProductSpace.toDual ℝ Ambient).symm T
  have he (e : OrthonormalBasis (Fin 3) ℝ Ambient) : (∑ i, T (e i)^2) = ‖v‖^2 := by
    simpa only [v,InnerProductSpace.toDual_symm_apply,Real.norm_eq_abs,sq_abs]
      using e.sum_sq_norm_inner_left v
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  simpa only [e,OrthonormalBasis.map_apply,EuclideanSpace.basisFun_apply,axis,iso_apply] using
    (he (e.map (iso hQ))).trans (he e).symm

theorem metric (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) :
    Chart.IsMetricOn (field g) univ :=
  RicciCoordinates.chart_metric
    ⟨isOpen_univ,hg.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
      fun y _ => Matrix.isHermitian_iff_isSymm.mp (hp y).isHermitian,
      fun y _ => (hp y).det_pos.ne'⟩ hg.contDiffOn

include hQ

theorem pullback (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) :
    Chart.MetricPullbackOn (euclideanOperator Q) (field (rotate Q g)) (field g)
      univ univ univ := by
  refine ⟨metric (rotate_smooth Q hg) (rotate_positive hQ hp),metric hg hp,
    (euclideanOperator Q).contDiff.contDiffOn,uniqueDiffOn_univ,Subset.rfl,
    fun _ _ => mem_univ _,rfl,fun x _ u v => ?_⟩
  rw [ContinuousLinearMap.fderiv]
  exact form_rotate Q g x u v

theorem christoffel (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) (x u v : Ambient) :
    euclideanOperator Q (Chart.christoffel (field (rotate Q g)) x u v) =
      Chart.christoffel (field g) (euclideanOperator Q x) (euclideanOperator Q u)
        (euclideanOperator Q v) := by
  have he := (pullback hQ hg hp).christoffel_map (mem_univ x) u v
  have hd : fderiv ℝ (euclideanOperator Q) = fun _ => euclideanOperator Q :=
    funext fun _ => ContinuousLinearMap.fderiv _
  rw [hd,fderiv_const_apply,_root_.zero_apply,_root_.zero_apply,zero_add] at he
  exact he

end Curvature.Initial.Continuity.Rotation
