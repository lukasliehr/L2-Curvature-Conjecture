import Curvature.Parabolic.Graph.Identities.Basic
import Curvature.Parabolic.GraphCoefficients.Bilinear

/-!
# Horizontal and vertical projections of the graph coordinates
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph
open Sobolev (Domain axis sum_coord_axis)

def horizontal : Ambient →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun i : Fin 2 => x i.castSucc
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def vertical : Ambient →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last 2)

@[simp] theorem horizontal_apply (x : Ambient) (i : Fin 2) :
    horizontal x i = x i.castSucc := rfl

theorem vertical_apply (x : Ambient) : vertical x = x (Fin.last 2) := rfl

@[simp] theorem horizontal_point (y : Plane) (z : ℝ) : horizontal (point y z) = y :=
  PiLp.ext (point_horizontal y z)

@[simp] theorem vertical_point (y : Plane) (z : ℝ) : vertical (point y z) = z :=
  point_vertical y z

@[simp] theorem point_split (x : Ambient) : point (horizontal x) (vertical x) = x := by
  apply PiLp.ext
  intro i
  exact Fin.lastCases (point_vertical _ _) (fun j => point_horizontal _ _ j) i

@[simp] theorem horizontal_Φ (f : Label → ℝ) (w : Label) : horizontal (Φ f w) = w.2 :=
  horizontal_point _ _

@[simp] theorem vertical_Φ (f : Label → ℝ) (w : Label) : vertical (Φ f w) = f w :=
  vertical_point _ _

theorem q_pair (p : Plane) (v : Ambient) : ⟪q p,v⟫ = vertical v - ⟪p,horizontal v⟫ := by
  calc
    _ = ⟪point (-p) 1,point (horizontal v) (vertical v)⟫ := by rw [point_split]; rfl
    _ = _ := by rw [point_inner,inner_neg_left,one_mul]; ring

variable {J : Set ℝ} {f : Label → ℝ}

theorem labels_horizontal {x : Ambient} (hx : x ∈ image J f) :
    (labels J f x).2 = horizontal x := by
  rw [← horizontal_Φ f (labels J f x),labels_right hx]

theorem SpatialRegular.differential (h : SpatialRegular J f) {t : ℝ} (ht : t ∈ J)
    (y v : Plane) : fderiv ℝ (fun x => f (t,x)) y v = ⟪slope f (t,y),v⟫ := by
  conv_lhs => rw [← sum_coord_axis v]
  conv_rhs => rw [← sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right,
    ← h.slope_apply ht]
  exact Finset.sum_congr rfl fun _ _ => by simp [axis,EuclideanSpace.inner_single_right]

end Curvature.Parabolic.Graph
