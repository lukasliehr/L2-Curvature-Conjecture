import Curvature.Initial.IncomingMultipliers.Slice

/-!
# State derivatives in terms of the three trace arrays

Lemma 53.22 (`st:fd067-2:incoming`). The graph Hessian uses
the upward normal and the ambient connection. The lapse derivative
uses a tangent direction, so the normal part of the lapse covector
vanishes on that argument. The same chain rule works at both caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingMultipliers
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times)
open RicciCoordinates (Mat grad form)
open Sobolev (axis classicalGradient)
open ForcedStrip.Norms (Horizontal Represents size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Action)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open scoped RealInnerProductSpace
open Parabolic.Graph (X horizontal q)
open Sobolev (sum_coord_axis)
open RicciCoordinates (coord)

private theorem musical {G : Mat 3} (hp : G.PosDef) (L : Ambient →L[ℝ] ℝ) (v : Ambient) :
    form G (euclideanOperator G⁻¹ (WithLp.toLp 2 fun j => L (axis j))) v = L v := by
  rw [RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian),
    Parabolic.Graph.form_inner,← euclideanOperator_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),euclideanOperator_one]
  conv_lhs => rw [← sum_coord_axis v]
  conv_rhs => rw [← sum_coord_axis v]
  simp only [sum_inner,real_inner_smul_left,map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [axis,EuclideanSpace.inner_single_left]

namespace Slice
variable {A B : ℝ} (s : Slice A B)

variable (y : Plane) (i j : Fin 2)

theorem point_derivative : fderiv ℝ s.point y (axis i) = X (s.tilt y) i :=
  ((s.smooth_point.differentiable (by simp) y).lineDeriv_eq_fderiv).symm.trans
    ((s.pref.spatial_regular.graph_derivative s.mem y i).lineDeriv)

theorem metric_derivative (k l : Fin 3) :
    along i (fun x => s.metric x k l) y = ∑ n, X (s.tilt y) i n * s.dg n k l y := by
  have hd := (coord k l).hasFDerivAt.comp y
    (((s.data.metric.differentiable (by simp) (s.point y)).hasFDerivAt.comp y
      (s.smooth_point.differentiable (by simp) y).hasFDerivAt))
  change fderiv ℝ (coord k l ∘ s.g ∘ s.point) y (axis i) = _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,s.point_derivative]
  conv_lhs => rw [← sum_coord_axis (X (s.tilt y) i)]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

theorem tilt_derivative :
    along i (fun x => s.tilt x j) y = Parabolic.Graph.hessian s.f (s.atPoint y) i j := by
  have hd := ((EuclideanSpace.proj j : Plane →L[ℝ] ℝ).contDiff.comp s.smooth_tilt).differentiable
    (by simp) y
  exact (hd.lineDeriv_eq_fderiv).symm

theorem lapse_along :
    along i s.lapse y = SpatialBounds.v s.pref.cap s.g s.f s.dt (s.atPoint y) (X (s.tilt y) i) := by
  let w := s.atPoint y
  let F := Continuity.a s.g s.f s.dt
  let L : Ambient →L[ℝ] Label :=
    ((s.dt w)⁻¹ • innerSL ℝ (q (s.tilt y))).prod horizontal
  let Z := fderivWithin ℝ F (Continuity.box s.pref.cap) w
  have hd : HasFDerivWithinAt F Z (Continuity.box s.pref.cap) w :=
    ((s.pref.smooth_a s.data.metric s.data.positive).differentiableOn
      (by simp) _ (s.parent y)).hasFDerivWithinAt
  have hm : MapsTo (fun z => (s.time,z)) univ (Continuity.box s.pref.cap) :=
    fun z _ => s.parent z
  have hv := ((hd.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) s.time y).hasFDerivWithinAt hm)
    |>.hasFDerivAt univ_mem).fderiv
  have hx : L (X (s.tilt y) i) = (0,axis i) := by
    change ((s.dt w)⁻¹ * ⟪q (s.tilt y),X (s.tilt y) i⟫,horizontal (X (s.tilt y) i)) = _
    rw [Parabolic.Graph.q_X,mul_zero,Parabolic.Graph.X,Parabolic.Graph.horizontal_point]
  have ha : along i s.lapse y = Z (0,axis i) := DFunLike.congr_fun hv (axis i)
  have he : form (s.metric y) (Continuity.gradA s.pref.cap s.g s.f s.dt w)
      (X (s.tilt y) i) = Z (L (X (s.tilt y) i)) :=
    musical (s.data.positive _) (Z.comp L) _
  change _ = form (s.metric y) (Continuity.gradA s.pref.cap s.g s.f s.dt w -
    Continuity.Na s.pref.cap s.g s.f s.dt w • Parabolic.Graph.N (s.metric y) (s.tilt y))
      (X (s.tilt y) i)
  rw [map_sub,sub_apply,map_smul,smul_apply,Parabolic.Graph.form_N_X (s.data.positive _),
    smul_zero,sub_zero,he,hx,ha]

theorem lapse_derivative :
    along i s.lapse y = ∑ l, X (s.tilt y) i l * s.v l y := by
  rw [s.lapse_along]
  conv_lhs => rw [← sum_coord_axis (X (s.tilt y) i)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

theorem theta_expansion :
    Parabolic.Graph.theta s.g s.f (s.atPoint y) i j =
      ∑ n, ∑ m, X (s.tilt y) j n * (X (s.tilt y) i m * s.theta m n y) := by
  have hx := s.pref.theta_tangent s.data (s.inside y) i j
  rw [← hx]
  simp only [theta,s.pref.theta_projected s.data (s.inside y)]
  change form _ (Continuity.projected _ _ _ (X (s.tilt y) i))
    (Continuity.projected _ _ _ (X (s.tilt y) j)) = _
  conv_lhs => rw [← sum_coord_axis (X (s.tilt y) i),← sum_coord_axis (X (s.tilt y) j)]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]

theorem connection_expansion :
    Parabolic.Graph.C (s.metric y) (grad s.g (s.point y)) (s.tilt y) i j =
      ∑ k, q (s.tilt y) k * (∑ l, ∑ m,
        X (s.tilt y) j m * (X (s.tilt y) i l *
          RicciCoordinates.G (s.metric y)⁻¹ (grad s.g (s.point y)) k l m)) := by
  rw [Parabolic.Graph.C,Matrix.of_apply,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,dotProduct]
  simp only [Parabolic.Graph.connection,WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  ring

end Slice
end Curvature.Initial.IncomingMultipliers
