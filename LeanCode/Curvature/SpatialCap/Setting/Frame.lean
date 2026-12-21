import Curvature.SpatialCap.Setting.Connection

/-!
# Spatial frame coordinates

Definition 128.1 (`st:spatial-cap:setting`), (C7). The spatial frame
and its coordinate inverse are maps between Euclidean three-spaces.
The pullback of the induced metric under the frame map is Euclidean.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSpace ChartSmooth)
open Harmonic (X)
open ScalarRegion (column areaWeight timeAxis)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)

namespace Cylinder

variable {p : Parameters} (C : Cylinder p) {z : ChartPoint}

theorem expand (hz : z ∈ p.K) {v : ChartPoint} (hv : v.1 = 0) :
    ∑ i : Fin 3, C.g z v (C.e i.succ z) • C.e i.succ z = v := by
  have hh : ∑ l : Fin 4, (Connection.sign l * C.g z v (C.e l z)) • C.e l z = v := by
    simp_rw [← C.coord hz]
    exact (C.frame z).sum_repr _
  have ht : C.g z v (C.e 0 z) = 0 :=
    (C.symm (p.subset hz) _ _).trans ((C.spatial_iff hz _).mpr hv)
  rw [Fin.sum_univ_succ,ht,mul_zero,zero_smul,zero_add] at hh
  simpa only [Connection.sign_succ,one_mul] using hh

theorem gram_spatial (hz : z ∈ p.K) (i j : Fin 3) :
    C.g z (C.e i.succ z) (C.e j.succ z) = if i = j then 1 else 0 := by
  simp [C.gram hz]

theorem spatial_pair (hz : z ∈ p.K) {v : ChartPoint} (hv : v.1 = 0) (w : ChartPoint) :
    ∑ i : Fin 3, C.g z v (C.e i.succ z) * C.g z w (C.e i.succ z) = C.g z v w := by
  rw [C.symm (p.subset hz) v w]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (C.g z w) (C.expand hz hv)

/-- Columns of the spatial frame in the x coordinates. -/
def columns (z : ChartPoint) : X →L[ℝ] X :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).smulRight (C.e i.succ z).2

def rows (z : ChartPoint) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v : X => WithLp.toLp 2 (fun i : Fin 3 => C.g z (0,v) (C.e i.succ z))
    map_add' := by
      intro v w
      ext i
      change C.g z (0,v+w) _ = C.g z (0,v) _ + C.g z (0,w) _
      rw [show ((0,v+w) : ChartPoint) = (0,v) + (0,w) by simp,map_add,add_apply]
    map_smul' := by
      intro r v
      ext i
      change C.g z (0,r • v) _ = r • C.g z (0,v) _
      rw [show ((0,r • v) : ChartPoint) = r • (0,v) by simp,map_smul,smul_apply] }

theorem rows_apply (z : ChartPoint) (v : X) (i : Fin 3) :
    C.rows z v i = C.g z (0,v) (C.e i.succ z) := rfl

theorem columns_apply (hz : z ∈ p.K) (v : X) :
    ((0,C.columns z v) : ChartPoint) = ∑ i : Fin 3, v i • C.e i.succ z := by
  apply Prod.ext
  · change 0 = (ContinuousLinearMap.fst ℝ ℝ X) (∑ i : Fin 3, v i • C.e i.succ z)
    rw [map_sum]
    simp [C.spatial hz]
  · simp [Fin.sum_univ_succ,columns]

theorem left (hz : z ∈ p.K) (v : X) : C.rows z (C.columns z v) = v := by
  ext j
  rw [C.rows_apply,C.columns_apply hz]
  simp [map_sum,C.gram_spatial hz]

theorem right (hz : z ∈ p.K) (v : X) : C.columns z (C.rows z v) = v := by
  have hh := C.columns_apply hz (C.rows z v)
  simp_rw [C.rows_apply] at hh
  exact congrArg Prod.snd (hh.trans (C.expand hz (v := (0,v)) rfl))

theorem rows_isometry (hz : z ∈ p.K) (v : X) :
    ‖C.rows z v‖^2 = C.slice z v v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [C.rows_apply,sq]
  exact C.spatial_pair hz (v := (0,v)) rfl (0,v)

theorem columns_isometry (hz : z ∈ p.K) (v : X) :
    C.slice z (C.columns z v) (C.columns z v) = ‖v‖^2 := by
  rw [← C.rows_isometry hz,C.left hz]

theorem frame_bounds (hz : z ∈ p.K) : ‖C.columns z‖ ≤ √p.Λ ∧ ‖C.rows z‖ ≤ √p.Λ := by
  have hh := C.comparison z (p.subset hz)
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt p.Λ_pos.le,← C.columns_isometry hz v]
    exact (inv_mul_le_iff₀ p.Λ_pos).mp (hh (C.columns z v)).1
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt p.Λ_pos.le,C.rows_isometry hz]
    exact (hh v).2

end Cylinder
end Curvature.SpatialCap
