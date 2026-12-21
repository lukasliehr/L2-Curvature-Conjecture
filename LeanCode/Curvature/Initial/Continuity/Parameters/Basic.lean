import Curvature.Initial.Continuity.Bootstrap
import Curvature.Initial.Continuity.Rotation.Prepared
import Curvature.Initial.Local.Maximal.Regular
import Curvature.Parabolic.Continuation.Threshold

/-!
# Parameter data for the incoming maximal graphs

Lemma 53.31 (`st:fd067-2:parameters`). Both fields use the same
smooth orthogonal matrix. Individual extensions at the last time
are obtained by restricting the corresponding maximal solutions.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity.Parameters
open Parabolic
open Parabolic.Graph (Field Label Plane Ambient)
open Parabolic.Continuation (domain ε₀)
open Sobolev (Domain axis)
open RicciCoordinates (Mat form field grad)
open Local (rotate)
local notation "ε" => Continuation.Threshold.ε

private def transp : Mat 3 →L[ℝ] Mat 3 :=
  LinearMap.toContinuousLinearMap {
    toFun A := Aᵀ
    map_add' _ _ := Matrix.transpose_add _ _
    map_smul' _ _ := rfl }

private def action : Mat 3 →L[ℝ] Ambient →L[ℝ] Ambient :=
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

theorem rotated_smooth {U : Set Plane} {Q : Plane → Mat 3}
    (hQ : ContDiffOn ℝ ∞ Q U) {g : Field} (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ ∞ (fun w : Plane × Ambient => rotate (Q w.1) g w.2) (U ×ˢ univ) := by
  have hc : ContDiffOn ℝ ∞ (fun w : Plane × Ambient => Q w.1) (U ×ˢ univ) :=
    hQ.comp contDiffOn_fst (fun _ hw => hw.1)
  exact ((transp.contDiff.comp_contDiffOn hc).mul (hg.comp_contDiffOn
    ((action.contDiff.comp_contDiffOn hc).clm_apply contDiffOn_snd))).mul hc

structure Family where
  g : Field
  k : Field
  data : Continuation.Data 1 (1/2) 2 g k
  small : Graph.deviation g ≤ ε
  Λ : Set Plane
  isOpen : IsOpen Λ
  Q : Plane → Mat 3
  orthogonal : ∀ l ∈ Λ, (Q l)ᵀ * Q l = 1
  smooth : ContDiffOn ℝ ∞ Q Λ
  S : Plane → WithTop ℝ
  last : ∀ l ∈ Λ, ((2:ℝ) : WithTop ℝ) < S l
  u : ∀ l ∈ Λ, Incoming (rotate (Q l) g) (rotate (Q l) k) (S l)
  slope : ∀ l (hl : l ∈ Λ) w, w ∈ box 2 → ‖Graph.slope (u l hl).solution.f w‖ ≤ ε/2

namespace Family
variable (F : Family) {l : Plane}

theorem rotated_data (hl : l ∈ F.Λ) :
    Continuation.Data 1 (1/2) 2 (rotate (F.Q l) F.g) (rotate (F.Q l) F.k) := by
  have hQ := F.orthogonal l hl
  refine ⟨Rotation.data hQ F.data.toData,F.data.lower_pos,F.data.ordered,fun x v => ?_⟩
  have he := F.data.bounds (euclideanOperator (F.Q l) x) (euclideanOperator (F.Q l) v)
  rw [Local.norm_map hQ] at he
  rw [Local.form_rotate]
  exact he

theorem prepared (hl : l ∈ F.Λ) : Local.Prepared 1 (rotate (F.Q l) F.g) (rotate (F.Q l) F.k) :=
  ⟨(F.rotated_data hl).toData,(Rotation.deviation (F.orthogonal _ hl) F.g).trans_le
    (F.small.trans (Continuation.Threshold.small.trans (min_le_left _ _)))⟩

def closed (l : Plane) (hl : l ∈ F.Λ) :
    Continuation.ClosedSolution (rotate (F.Q l) F.g) (rotate (F.Q l) F.k) (-2) 2 :=
  let t := (Local.Maximal.later (F.last l hl)).choose
  have ht := (Local.Maximal.later (F.last l hl)).choose_spec
  have h : ((2+(t-2) : ℝ) : WithTop ℝ) ≤ F.S l := by
    rw [add_sub_cancel]
    exact ht.2.le
  ⟨by norm_num,t-2,sub_pos.mpr ht.1,Local.Maximal.«prefix» (F.u l hl).solution
    (by have hh : 2 < t := ht.1; linarith) h⟩

theorem initial (l : Plane) (hl : l ∈ F.Λ) (y : Plane) :
    (F.closed l hl).r (-2,y) = 0 := add_left_cancel ((F.u l hl).initial y)

def dataSet : Continuation.Parameters 2 where
  dimension := by decide
  Λ := F.Λ
  isOpen := F.isOpen
  a := -2
  b := 2
  span := by norm_num
  R := 1
  lo := 1/2
  hi := 2
  g l := rotate (F.Q l) F.g
  k l := rotate (F.Q l) F.k
  data _ hl := F.rotated_data hl
  small _ hl := (F.prepared hl).small
  smooth := (rotated_smooth F.smooth F.data.metric).prodMk (rotated_smooth F.smooth F.data.tensor)
  solution := F.closed
  initial := F.initial
  slope_le l hl w hw := (F.slope l hl w hw).trans ((half_le_self Continuation.Threshold.positive.le).trans
    (Continuation.Threshold.small.trans (min_le_left ..)))

end Family
end Curvature.Initial.Continuity.Parameters
