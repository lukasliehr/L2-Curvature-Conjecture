import Curvature.Geometry.RicciCoordinates.Metric
import Curvature.Analysis.MatrixEstimates
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Cartesian graph coordinates

The vertical coordinate is last. Vectors use the Euclidean norm
and matrices use the Frobenius norm. Matrix operator norms are
always taken after applying `euclideanOperator`.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph

open RicciCoordinates (Mat form form_apply form_axis)
open Sobolev (Domain axis sum_coord_axis)

abbrev Plane := Domain 2
abbrev Ambient := Domain 3
abbrev Field := Ambient → Mat 3

def point (y : Plane) (z : ℝ) : Ambient :=
  WithLp.toLp 2 (Fin.snoc y.ofLp z)

@[simp] theorem point_horizontal (y : Plane) (z : ℝ) (i : Fin 2) :
    point y z i.castSucc = y i := Fin.snoc_castSucc (α := fun _ : Fin 3 => ℝ) z y.ofLp i

@[simp] theorem point_vertical (y : Plane) (z : ℝ) :
    point y z (Fin.last 2) = z := Fin.snoc_last (α := fun _ : Fin 3 => ℝ) z y.ofLp

@[simp] theorem point_two (y : Plane) (z : ℝ) : point y z 2 = z := point_vertical y z

theorem point_inj {x y : Plane} {s t : ℝ} (h : point x s = point y t) :
    x = y ∧ s = t := by
  refine ⟨PiLp.ext fun i => ?_,?_⟩
  · rw [← point_horizontal x s,← point_horizontal y t,h]
  · rw [← point_vertical x s,← point_vertical y t,h]

def pointMap : Plane × ℝ →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap {
    toFun w := point w.1 w.2
    map_add' u v := by
      apply PiLp.ext
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    map_smul' t v := by
      apply PiLp.ext
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }

theorem point_norm_sq (y : Plane) (z : ℝ) : ‖point y z‖ ^ 2 = ‖y‖ ^ 2 + z^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_castSucc,EuclideanSpace.real_norm_sq_eq]
  simp

def lift (p : Plane) : Plane →L[ℝ] Ambient :=
  pointMap ∘L (ContinuousLinearMap.id ℝ Plane).prod (innerSL ℝ p)

theorem lift_apply (p v : Plane) : lift p v = point v ⟪p,v⟫ := rfl

theorem lift_injective (p : Plane) : Function.Injective (lift p) :=
  fun _ _ he => (point_inj he).1

theorem lift_norm_sq (p v : Plane) : ‖lift p v‖ ^ 2 = ‖v‖ ^ 2 + ⟪p,v⟫ ^ 2 :=
  point_norm_sq _ _

def X (p : Plane) (i : Fin 2) := point (axis i) (p i)

theorem lift_axis (p : Plane) (i : Fin 2) : lift p (axis i) = X p i := by
  simp [lift_apply,X,axis,EuclideanSpace.inner_single_right]

theorem X_horizontal (p : Plane) (i j : Fin 2) : X p i j.castSucc = if j = i then 1 else 0 := by
  simp [X,axis]

theorem X_vertical (p : Plane) (i : Fin 2) : X p i (Fin.last 2) = p i :=
  point_vertical _ _

def q (p : Plane) := point (-p) 1

theorem q_ne (p : Plane) : q p ≠ 0 := by
  intro he
  have hh : q p (Fin.last 2) = 1 := point_vertical _ _
  rw [he,PiLp.zero_apply] at hh
  exact zero_ne_one hh

variable {n : ℕ}

theorem form_inner (G : Mat n) (u v : Domain n) :
    form G u v = ⟪u,euclideanOperator G v⟫ := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    euclideanOperator_apply,form_apply]
  change _ = u.ofLp ⬝ᵥ G *ᵥ v.ofLp
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem form_dot (G : Mat n) (v : Domain n) :
    form G v v = v.ofLp ⬝ᵥ G *ᵥ v.ofLp :=
  (form_inner G v v).trans (matrix_form_inner G v).symm

theorem form_one (u v : Domain n) : form 1 u v = ⟪u,v⟫ := by
  rw [form_inner,euclideanOperator_one]

theorem form_sub (G H : Mat n) (u v : Domain n) :
    form (G-H) u v = form G u v - form H u v := by
  simp only [form_apply,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

end Curvature.Parabolic.Graph
