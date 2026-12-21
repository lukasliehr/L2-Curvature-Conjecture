import Curvature.Initial.Local.Rotations

/-!
# Six fixed rotation charts

Lemma 45.12 (`st:fd057-1:rotation-charts`). Retain the increasing
coordinate order and the actual rotation from Definition 44.4.
The compact cores use 9/16, inside the smaller open cover at 1/2.
-/

open Filter Matrix Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RotationCharts
open Angular (Sphere)
open Parabolic.Graph (Ambient Plane)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Local.Rotation (Index sign patch project inverse frame)

def V (c : Index) := patch (1/2) c
def K (c : Index) : Set Sphere := {w | 9/16 ≤ sign c * w.val c.1}
def coords (c : Index) : Set Plane := (fun w : Sphere => project c w.val) '' K c
def Q (c : Index) := frame c ∘ inverse c

theorem six : Fintype.card Index = 6 := by decide

theorem compact (c : Index) : IsCompact (K c) :=
  (isClosed_le continuous_const (Local.Rotation.continuous_component c)).isCompact

theorem subset (c : Index) : K c ⊆ V c :=
  fun _ hw => lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 9/16) hw

theorem inside (c : Index) : K c ⊆ patch 0 c :=
  (subset c).trans (subset_closure.trans (Local.Rotation.narrow c))

theorem cover (w : Sphere) : ∃ c, w ∈ K c := by
  by_contra! h
  have hb (i : Fin 3) : w.val i ^ 2 ≤ (9/16:ℝ)^2 := by
    have hu := h (i,true)
    have hl := h (i,false)
    simp only [K,mem_setOf_eq,sign,if_true,Bool.false_eq_true,if_false,not_le,one_mul,
      neg_one_mul] at hu hl
    nlinarith
  have he := EuclideanSpace.real_norm_sq_eq w.val
  rw [Local.Rotation.unit,Fin.sum_univ_three] at he
  linarith [hb 0,hb 1,hb 2]

theorem neighbourhood (c : Index) :
    IsOpen (patch 0 c) ∧ closure (V c) ⊆ patch 0 c ∧
    Local.Rotation.Smooth (patch 0 c) (frame c) ∧ Local.Rotation.Valid (patch 0 c) (frame c) :=
  ⟨Local.Rotation.open_patch _ _,Local.Rotation.narrow c,
    Local.Rotation.smooth_frame Subset.rfl,fun _ hw => Local.Rotation.frame_spec hw⟩

theorem coords_compact (c : Index) : IsCompact (coords c) :=
  (compact c).image ((Local.Rotation.project_smooth c).continuous.comp continuous_subtype_val)

theorem coords_inside (c : Index) : coords c ⊆ ball 0 1 := by
  rintro _ ⟨w,hw,rfl⟩
  exact Local.Rotation.project_ball (inside c hw)

theorem Q_spec (c : Index) {y : Plane} (hy : y ∈ ball 0 1) :
    (Q c y)ᵀ * Q c y = 1 ∧ (Q c y).det = 1 ∧
      euclideanOperator (Q c y) (axis 2) = inverse c y := by
  obtain ⟨w,hw,he⟩ := Local.Rotation.inverse_mem c hy
  rw [Q,Function.comp_apply,← he]
  exact Local.Rotation.frame_spec hw

def matrixOf (n : ℕ) : (Fin n → Fin n → ℝ) →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem Q_smooth (c : Index) : ContDiffOn ℝ ∞ (Q c) (ball 0 1) := by
  have he (i j) : ContDiffOn ℝ ∞ (fun y => Q c y i j) (ball 0 1) :=
    ((neighbourhood c).2.2.1 c i j).mono (fun y hy => ⟨hy,Local.Rotation.inverse_mem c hy⟩)
  exact (matrixOf 3).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => he i j)

end Curvature.Initial.RotationCharts
