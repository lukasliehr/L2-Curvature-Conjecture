import Curvature.Initial.SelectedStrip.Basic
import Curvature.Initial.CutoffData

/-!
# The angular phase of a uniform family of maximal strips

For `st:fg057-1:selection`, pick the horizontal axes separately in
each direction. No smoothly varying basis on the whole sphere
is needed. The phase uses the physical inverse of the very same
maximal solution, with its continuation through the initial face.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.StripSelection
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open ForcedStrip (Phase S2)
open Continuity (times box Incoming)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis)
open Local (rotate)
open Strip (Uniform Directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {e D CL CG : ℝ} {g k : Field}

structure Frame where
  Q : Sphere → Matrix3
  orthogonal : ∀ w, (Q w)ᵀ * Q w = 1
  last : ∀ w, euclideanOperator (Q w) (axis 2) = w.val

def Frame.standard : Frame :=
  let i := fun w => (Local.RotationCover.small.cover w).choose
  let h := fun w => Local.RotationCover.small.valid (i w) w
    (Local.RotationCover.small.cover w).choose_spec
  ⟨fun w => Local.RotationCover.small.Q (i w) w.val,fun w => (h w).1,fun w => (h w).2.2⟩

private theorem local_height {Q : Matrix3} {T : WithTop ℝ}
    (v : Directional e D CL CG g k Q T) {z : Label} (hz : z ∈ box 2) :
    ∃ (O : Set Label) (f : Label → ℝ), IsOpen O ∧ z ∈ O ∧ ContDiffOn ℝ ∞ f O ∧
      EqOn f v.graph.solution.f (O ∩ box 2) := by
  obtain ⟨t,ht,ht'⟩ := Local.Maximal.later v.later
  have h := GraphExtension.rising v.graph v.collar ht'
  exact ⟨_,_,h.open_strip,⟨hz.1.2.trans_lt ht,trivial⟩,h.smooth,
    fun z hz => GraphExtension.plus_at hz.2.1.1 z.2⟩

private theorem inverse_height {Q : Matrix3} {T : WithTop ℝ} (hQ : Qᵀ*Q = 1)
    (v : Directional e D CL CG g k Q T) {z : Label} (hz : z ∈ box 2) :
    Strip.Charts.physical Q T v.graph.solution.f
      (euclideanOperator Q (Φ v.graph.solution.f z)) = z.1 := by
  rw [Strip.Charts.physical,Function.comp_apply,Continuity.Transport.transpose_left hQ]
  have hs := (WithTop.coe_le_coe.mpr hz.1.2).trans_lt v.later
  rw [← GraphExtension.Phi_at (f := v.graph.solution.f) hz.1.1 z.2]
  exact Strip.Charts.identity v.graph hs z.2

variable (U : Uniform e D CL CG g k) (B : Frame)

def phase : Phase where
  Q := B.Q
  orthogonal := B.orthogonal
  last := B.last
  f w := (U.member (B.Q w) (B.orthogonal w)).graph.solution.f
  dt w := (U.member (B.Q w) (B.orthogonal w)).graph.solution.dt
  pre w := Continuity.incoming_prefix _ (right_mem_Icc.mpr (by norm_num))
    (U.member (B.Q w) (B.orthogonal w)).later
  flat w := (U.member (B.Q w) (B.orthogonal w)).collar
  local_f w _ hz := local_height (U.member (B.Q w) (B.orthogonal w)) hz
  u z := Strip.Charts.physical (B.Q z.2) (U.S (B.Q z.2))
    (U.member (B.Q z.2) (B.orthogonal z.2)).graph.solution.f z.1
  inverse w _ hz := inverse_height (B.orthogonal w)
    (U.member (B.Q w) (B.orthogonal w)) hz


theorem height (w : Sphere) (y : Plane) : 7/4 ≤ (phase U B).f w (2,y) := by
  have h : |(phase U B).f w (2,y) - 2| ≤ 1/4 :=
    ((U.member (B.Q w) (B.orthogonal w)).caps U.slope U.height U.lapse
      (show (2,y) ∈ box 2 from ⟨right_mem_Icc.mpr (by norm_num),trivial⟩)).2.1
  linarith only [(abs_le.mp h).1]

theorem ball_subset (w : Sphere) : ball (0:Ambient) (7/4) ⊆ (phase U B).inside w := by
  intro x hx
  have hn := mem_ball_zero_iff.mp hx
  have h := abs_real_inner_le_norm x w.val
  rw [Local.Rotation.unit,mul_one] at h
  have h₁ := abs_lt.mp (h.trans_lt hn)
  exact ((phase U B).inside_iff w x).mpr ⟨by linarith only [h₁.1],
    h₁.2.trans_le (height U B w _)⟩

end Curvature.Initial.StripSelection
