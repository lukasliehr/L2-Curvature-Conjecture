import Curvature.Initial.OverlapCoefficients.Basic
import Curvature.Initial.OverlapCoefficients.Physical
import Curvature.Initial.Continuity.Rotation.Orders

/-!
# Uniform rotated jets on the normalized shell

Both fixed orthogonal bases and variable rotation charts are allowed.
The second case retains all rotation derivatives at the chart centre.
-/

open Filter Set Matrix Metric
open scoped Matrix.Norms.Frobenius ContDiff Real Topology ENNReal
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Curvature.Graph (JetBound)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open SpatialRemainders (Source)
open Local (rotate conjugate)
open Local.Rotation (Index)
open RotationCharts (Q coords coords_inside Q_spec Q_smooth)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {S : Setup c} {p : Parameters S}

structure Sample (p : Parameters S) where
  d : CutoffInput p
  z : Source
  u : Plane
  R : Plane → Mat 3
  chart : (∃ i : Index, u ∈ coords i ∧ R = Q i) ∨
    (∃ T : Mat 3, Tᵀ * T = 1 ∧ u = 0 ∧ R = fun _ => T)
  shell : 5/8 < ‖position z‖ ∧ ‖position z‖ < 2
  slope : ‖z.2.2‖ ≤ 1/2

namespace Sample
variable (s : Sample p)

def base : Domain := (s.z,s.u)
def η := s.d.d.η.toReal
def rotation (y : Domain) := s.R y.2
def center (y : Domain) := euclideanOperator (s.rotation y) (position y.1)
def field (y : Domain) := rotate (s.rotation y) s.d.g
def second (y : Domain) := rotate (s.rotation y) s.d.k
def joint (y : Domain) := pack (state (s.field y) (s.second y) y.1)
def background (_s : Sample p) (y : Domain) := pack (flat y.1.2.2)

theorem angle : ‖s.u‖ ≤ 1 := by
  rcases s.chart with ⟨i,hi,_⟩|⟨_,_,h,_⟩
  · exact (mem_ball_zero_iff.mp (coords_inside i hi)).le
  rw [h,norm_zero]
  norm_num

theorem orthogonal : ∀ᶠ u in 𝓝 s.u, (s.R u)ᵀ * s.R u = 1 := by
  rcases s.chart with ⟨i,hi,h⟩|⟨T,hT,_,h⟩
  · rw [h]
    exact (isOpen_ball.eventually_mem (coords_inside i hi)).mono fun _ hv => (Q_spec i hv).1
  rw [h]
  exact .of_forall fun _ => hT

theorem orthogonal_at : (s.R s.u)ᵀ * s.R s.u = 1 := s.orthogonal.self_of_nhds

theorem valid : ∀ᶠ y in 𝓝 s.base, (s.rotation y)ᵀ * s.rotation y = 1 :=
  (continuous_snd.continuousAt (x := s.base)).eventually s.orthogonal

theorem in_shell : s.center s.base ∈ Cap.overlap := by
  change 5/8 ≤ ‖euclideanOperator (s.R s.u) (position s.z)‖ ∧
    ‖euclideanOperator (s.R s.u) (position s.z)‖ ≤ 2
  rw [Local.norm_map s.orthogonal_at]
  exact ⟨s.shell.1.le,s.shell.2.le⟩

theorem smooth_R : ContDiffAt ℝ ∞ s.R s.u := by
  rcases s.chart with ⟨i,hi,h⟩|⟨_,_,_,h⟩
  · rw [h]
    exact (Q_smooth i).contDiffAt (isOpen_ball.mem_nhds (coords_inside i hi))
  rw [h]
  exact contDiffAt_const

private theorem norm_bound {T : Mat 3} (hT : Tᵀ * T = 1) : ‖T‖ ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [matrix_basis_sum T e]
  simp_rw [Local.norm_map hT,e.orthonormal.1]
  norm_num

theorem rotations (p : Parameters S) (n : ℕ) :
    JetBound n (base : Sample p → Domain) (fun _ => 1) rotation := by
  have hr : JetBound n (u : Sample p → Plane) (fun _ => 1) R := by
    refine ⟨smooth_R,fun _ => zero_le_one,fun j hj => ?_⟩
    obtain ⟨B,hB,h⟩ := RotationCharts.uniform n
    refine ⟨max 2 B,by positivity,fun t => ?_⟩
    rw [mul_one]
    rcases t.chart with ⟨i,hi,hr⟩|⟨T,hT,_,hr⟩
    · rw [hr]
      have he := h i j hj _ hi
      unfold RotationCharts.cost at he
      exact le_trans (le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _))
          (norm_nonneg _)) (he.trans (le_max_right ..))
    rw [hr]
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · rw [norm_iteratedFDeriv_zero]
      exact (norm_bound hT).trans (le_max_left ..)
    rw [iteratedFDeriv_const_of_ne hj.ne',Pi.zero_apply,norm_zero]
    positivity
  let L := ContinuousLinearMap.snd ℝ Source Plane
  have hl := JetBound.linear (g := fun _ : Sample p => L) (x := base)
    zero_le_one (norm_nonneg L) (fun _ => le_rfl) angle n
  exact JetBound.comp (x := base) (u := fun _ => L) hr hl

def action : Mat 3 →L[ℝ] Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap {
    toFun := euclideanOperator
    map_add' A B := by
      apply ContinuousLinearMap.ext
      intro x
      rw [_root_.add_apply,euclideanOperator_apply,Matrix.add_mulVec]
      rfl
    map_smul' c A := by
      apply ContinuousLinearMap.ext
      intro x
      rw [_root_.smul_apply,euclideanOperator_apply,Matrix.smul_mulVec]
      rfl }

private def transposeL : Mat 3 →L[ℝ] Mat 3 :=
  LinearMap.toContinuousLinearMap {
    toFun A := Aᵀ
    map_add' _ _ := Matrix.transpose_add _ _
    map_smul' _ _ := rfl }

theorem centers (p : Parameters S) (n : ℕ) :
    JetBound n (base : Sample p → Domain) (fun _ => 1) center := by
  let L := positionL ∘L ContinuousLinearMap.fst ℝ Source Plane
  have hl := JetBound.linear (g := fun _ : Sample p => L) (x := base)
    (show (0:ℝ) ≤ 2 by norm_num) (norm_nonneg L) (fun _ => le_rfl) (fun t => t.shell.2.le) n
  exact ((rotations p n).post action).act hl

theorem conjugates (p : Parameters S) (n : ℕ) :
    JetBound n (base : Sample p → Domain) (fun _ => 1)
      (fun t y => conjugate (t.rotation y)) := by
  let M := ContinuousLinearMap.mul ℝ (Mat 3)
  let L := ContinuousLinearMap.compL ℝ (Mat 3) (Mat 3) (Mat 3)
  have h := rotations p n
  have hl := ((h.post transposeL).post M)
  have hr := h.post M.flip
  exact JetBound.fixed L hr hl

end Sample

end Curvature.Initial.OverlapCoefficients
