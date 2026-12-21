import Curvature.Initial.Local.Rotation.Basic
import Curvature.Parabolic.Graph.Identities.Coordinates
import Curvature.Sobolev.ThreeSmooth

/-!
# A global orthonormal chart of an entire graph

Lemma 49.38 (`st:fd062-3:graph`). The chosen coordinates may have
either orientation. Orthogonal projection gives an inverse on the
graph and maps points of an ambient ball into the planar disk.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.EntireGraph
open Parabolic.Graph (Plane Ambient horizontal vertical point pointMap lift
  point_split point_norm_sq horizontal_point vertical_point)
open RicciCoordinates (Mat)
open Sobolev (axis classicalGradient)
open Local (iso norm_map)

def F (Q : Mat 3) (f : Plane → ℝ) (y : Plane) := euclideanOperator Q (point y (f y))
def P (Q : Mat 3) (f : Plane → ℝ) := range (F Q f)
def foot (Q : Mat 3) (x : Ambient) := horizontal (euclideanOperator Qᵀ x)
def height (Q : Mat 3) (x : Ambient) := vertical (euclideanOperator Qᵀ x)
def base (Q : Mat 3) (y : Plane) := euclideanOperator Q (point y 0)

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)

theorem graph_eq (Q : Mat 3) (f : Plane → ℝ) (y : Plane) :
    F Q f y = base Q y + f y • euclideanOperator Q (axis 2) := by
  rw [F,base,← map_smul,← map_add]
  apply congrArg
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [axis]
  · have hj : j.castSucc ≠ (2 : Fin 3) := by fin_cases j <;> decide
    simp [axis,hj]

theorem foot_smooth (Q : Mat 3) : ContDiff ℝ ∞ (foot Q) :=
  horizontal.contDiff.comp (euclideanOperator Qᵀ).contDiff

theorem height_smooth (Q : Mat 3) : ContDiff ℝ ∞ (height Q) :=
  vertical.contDiff.comp (euclideanOperator Qᵀ).contDiff

include hf in
theorem smooth (Q : Mat 3) : ContDiff ℝ ∞ (F Q f) :=
  (euclideanOperator Q).contDiff.comp (pointMap.contDiff.comp (contDiff_id.prodMk hf))

theorem differential (f : Plane → ℝ) (y v : Plane) :
    fderiv ℝ f y v = ⟪classicalGradient f y,v⟫ := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  conv_rhs => rw [← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => by
    change v i * classicalGradient f y i = _
    simp [axis,EuclideanSpace.inner_single_right]

theorem norm_gradient (f : Plane → ℝ) (y : Plane) : ‖classicalGradient f y‖ = ‖fderiv ℝ f y‖ := by
  rw [show fderiv ℝ f y = innerSL ℝ (classicalGradient f y) from
    ContinuousLinearMap.ext (differential f y),innerSL_apply_norm]

include hf in
theorem tangent (Q : Mat 3) (y v : Plane) :
    fderiv ℝ (F Q f) y v = euclideanOperator Q (lift (classicalGradient f y) v) := by
  have hd := (euclideanOperator Q).hasFDerivAt.comp y
    (pointMap.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk
      (hf.differentiable (by simp) y).hasFDerivAt))
  refine (DFunLike.congr_fun hd.fderiv v).trans ?_
  change euclideanOperator Q (point v (fderiv ℝ f y v)) = _
  rw [differential]
  rfl

include hQ

theorem project (x : Ambient) :
    euclideanOperator Q (point (foot Q x) (height Q x)) = x := by
  rw [foot,height,point_split,← euclideanOperator_mul,mul_eq_one_comm.mp hQ,euclideanOperator_one]

theorem foot_right (y : Plane) (z : ℝ) :
    foot Q (euclideanOperator Q (point y z)) = y := by
  rw [foot,← euclideanOperator_mul,hQ,euclideanOperator_one,horizontal_point]

theorem height_right (y : Plane) (z : ℝ) :
    height Q (euclideanOperator Q (point y z)) = z := by
  rw [height,← euclideanOperator_mul,hQ,euclideanOperator_one,vertical_point]

theorem base_range : range (base Q) = {x | ⟪x,euclideanOperator Q (axis 2)⟫ = 0} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact Local.height_axis hQ rfl y 0
  · intro hx
    have hh := Local.height_axis hQ rfl (foot Q x) (height Q x)
    rw [project hQ] at hh
    exact ⟨foot Q x,by rw [base,← show height Q x = 0 from hh.symm.trans hx,project hQ]⟩

theorem base_isometry : Isometry (base Q) := by
  refine Isometry.of_dist_eq fun y z => ?_
  have he : point y 0 - point z 0 = point (y-z) 0 :=
    (map_sub pointMap (y,0) (z,0)).symm.trans (by simp; rfl)
  rw [dist_eq_norm,dist_eq_norm,base,base,← map_sub,he,norm_map hQ]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [point_norm_sq])

theorem left_inv (f : Plane → ℝ) : Function.LeftInverse (foot Q) (F Q f) :=
  fun y => foot_right hQ y _

theorem mem_graph (f : Plane → ℝ) (x : Ambient) :
    x ∈ P Q f ↔ height Q x = f (foot Q x) := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [F,height_right hQ,foot_right hQ]
  · intro hx
    exact ⟨foot Q x,by rw [F,← hx,project hQ]⟩

include hf in
theorem closed : IsClosed (P Q f) := by
  rw [show P Q f = {x | height Q x = f (foot Q x)} from Set.ext (mem_graph hQ f)]
  exact isClosed_eq (height_smooth Q).continuous (hf.continuous.comp (foot_smooth Q).continuous)

include hf in
theorem embedding : Topology.IsClosedEmbedding (F Q f) :=
  ⟨(left_inv hQ f).isEmbedding (foot_smooth Q).continuous (smooth hf Q).continuous,closed hQ hf⟩

theorem contraction (x z : Ambient) : dist (foot Q x) (foot Q z) ≤ dist x z := by
  have he : foot Q x - foot Q z = foot Q (x-z) := by rw [foot,foot,foot,map_sub,map_sub]
  rw [dist_eq_norm,dist_eq_norm,he]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hh := congrArg (fun w : Ambient => ‖w‖^2) (project hQ (x-z))
  rw [norm_map hQ,point_norm_sq] at hh
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hh

theorem disk (f : Plane → ℝ) (x : Ambient) (r : ℝ) :
    F Q f ⁻¹' closedBall x r ⊆ closedBall (foot Q x) r := by
  intro y hy
  have hd := (contraction hQ (F Q f y) x).trans (show dist (F Q f y) x ≤ r from hy)
  rwa [left_inv hQ f y] at hd

end Curvature.Initial.EntireGraph
