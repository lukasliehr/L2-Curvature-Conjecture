import Curvature.Initial.RotationCharts.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Round metric in the two retained coordinates

Lemma 45.12 (`st:fd057-1:rotation-charts`). Differentiating the
projection identity gives a left inverse of norm at most one. The
Christoffel symbols below are those of this pullback metric.
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RotationCharts
open Angular (Sphere)
open Parabolic.Graph (Ambient Plane)
open RicciCoordinates (Mat form field)
open Sobolev (axis sum_coord_axis)
open Local.Rotation (Index sign patch project inverse)

def projection (c : Index) : Ambient →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := project c
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def tangent (c : Index) (y : Plane) := fderiv ℝ (inverse c) y

def σ (c : Index) (y : Plane) : Mat 2 :=
  Matrix.of fun i j => ⟪tangent c y (axis i),tangent c y (axis j)⟫

def Γ (c : Index) (y : Plane) (k i j : Fin 2) := RicciCoordinates.Γ (σ c) k i j y

variable (c : Index) {y : Plane}

theorem projection_bound (x : Ambient) : ‖projection c x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Local.Rotation.norm_sq c x]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem projection_tangent (hy : y ∈ ball 0 1) (v : Plane) :
    projection c (tangent c y v) = v := by
  have hd := ((Local.Rotation.inverse_smooth c).contDiffAt (isOpen_ball.mem_nhds hy))
    |>.differentiableAt (by simp)
  have he : projection c ∘ inverse c = id := funext (Local.Rotation.right c)
  have hh := (projection c).hasFDerivAt.comp y hd.hasFDerivAt
  rw [he] at hh
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_id _)) v

theorem form_eq (y v w : Plane) :
    form (σ c y) v w = ⟪tangent c y v,tangent c y w⟫ := by
  rw [RicciCoordinates.form_apply]
  conv_rhs =>
    lhs; arg 2; rw [← sum_coord_axis v]
  conv_rhs =>
    rhs; arg 2; rw [← sum_coord_axis w]
  simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,σ,Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lower (hy : y ∈ ball 0 1) (v : Plane) : ‖v‖^2 ≤ form (σ c y) v v := by
  rw [form_eq,real_inner_self_eq_norm_sq]
  have h := projection_bound c (tangent c y v)
  rw [projection_tangent c hy] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem symmetric (y : Plane) : (σ c y).IsSymm :=
  Matrix.IsSymm.ext fun i j => real_inner_comm (tangent c y (axis i)) (tangent c y (axis j))

theorem definite (hy : y ∈ ball 0 1) : (σ c y).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr
    (symmetric c y),?_⟩
  intro v hv
  let z : Plane := WithLp.toLp 2 v
  have hn : z ≠ 0 := fun h => hv (congrArg (fun x : Plane => x.ofLp) h)
  rw [star_trivial]
  exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).trans_le
    ((lower c hy z).trans_eq (Parabolic.Graph.form_dot _ _))

theorem smooth (c : Index) : ContDiffOn ℝ ∞ (σ c) (ball 0 1) := by
  have h (i : Fin 2) : ContDiffOn ℝ ∞ (fun z => tangent c z (axis i)) (ball 0 1) :=
    ((Local.Rotation.inverse_smooth c).fderiv_of_isOpen isOpen_ball
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const
  exact (matrixOf 2).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => (h i).inner ℝ (h j))

theorem metric : RicciCoordinates.Metric₂ (σ c) (ball 0 1) :=
  ⟨isOpen_ball,(smooth c).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),fun y _ => symmetric c y,
    fun _ hy => (definite c hy).det_pos.ne'⟩

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun y => (σ c y)⁻¹) (ball 0 1) := by
  refine isOpen_ball.contDiffOn_iff.mpr fun y hy => ?_
  have hu := (definite c hy).isUnit
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ hu.unit).comp y ((smooth c).contDiffAt (isOpen_ball.mem_nhds hy))

theorem symbols (hy : y ∈ ball 0 1) (k i j : Fin 2) :
    Γ c y k i j = Chart.christoffel (field (σ c)) y (axis i) (axis j) k :=
  RicciCoordinates.Γ_chart (metric c) (smooth c) hy k i j

theorem symbols_smooth (k i j : Fin 2) : ContDiffOn ℝ ∞ (fun y => Γ c y k i j) (ball 0 1) := by
  have hv := (RicciCoordinates.chart_metric (metric c) (smooth c)).smooth_christoffel
  refine ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn
    ((hv.clm_apply (contDiffOn_const (c := axis i))).clm_apply
      (contDiffOn_const (c := axis j)))).congr ?_
  intro y hy
  exact symbols c hy k i j

end Curvature.Initial.RotationCharts
