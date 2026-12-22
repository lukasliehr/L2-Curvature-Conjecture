import Curvature.Initial.Cap.Data
import Curvature.Initial.SelectedStrip
import Curvature.Initial.StripSelection
import Curvature.Initial.SelectedCutoff.Regularity
import Curvature.Sharp.Setting.Basic

/-!
# One preparation for the physical cap and the buffer

Definition 72.16 (`st:fm096-2:cap-seed`). The strip preparation
already fixes the extension witnesses, the ordered derivative
comparison and the graph improvement witness. Keep the cap profiles
separate from the order-64 profile of the strip. Only the buffer
datum requires a strictly positive input size.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.PreparedInitial.Seed

open Curvature.Initial
open Angular (Sphere)
open Parabolic.Graph (Ambient Label Plane Φ horizontal vertical)
open Annulus (CutoffInput Parameters)
open StripSelection (Frame)
open Continuity (box)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

structure Choices (p : Parameters A) where
  strip : SelectedStrip.Preparation p
  standard : strip.dyadic.cutoff = Heat.Bands.Cutoff.standard
  fourier : Sharp.Cutoff
  heat : Heat.Profiles
  spatial : CutoffData.Spatial

namespace Choices

variable (P : Choices p)

/-- Every admissible strip preparation is allowed, including an arbitrary
improvement witness at the specified preparation constant. -/
def buffer : CutoffData.Choices p where
  dyadic := P.strip.dyadic
  standard := P.standard
  C₀ := P.strip.Cp
  D := P.strip.D₀
  CL := P.strip.CL
  εL := P.strip.εL
  constant := P.strip.witness.constant
  bootstrap := P.strip.witness.D_one
  local_bound := P.strip.witness.CL_one
  positive := P.strip.witness.threshold.1

theorem profiles :
    2 ≤ P.heat.N ∧ P.buffer.dyadic = P.strip.dyadic ∧
    P.buffer.dyadic.profiles.N = 64 ∧ P.buffer.dyadic.cutoff = Heat.Bands.Cutoff.standard ∧
    CutoffData.types.members = {(0,0),(1,0),(0,1),(1,1),(0,2)} :=
  ⟨P.heat.order,rfl,rfl,P.standard,rfl⟩

abbrev threshold := P.strip.threshold

theorem threshold_eq : P.threshold =
    min P.buffer.εL (min 1 (Parabolic.Continuation.Threshold.ε / (3*P.buffer.C₀))) :=
  P.strip.threshold_eq

theorem threshold_pos : 0 < P.threshold := P.strip.threshold_pos

variable (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) (B : Frame)

def selected (w : Sphere) : SelectedStrip.Datum P.strip := ⟨D,hs,w⟩

theorem normalized (w : Sphere) (x : Ambient) :
    (P.selected D hs w).ε ∈ Icc 0 P.threshold ∧ (P.selected D hs w).ε ≤ p.η₁ ∧
    D.h x = D.g₀ ((4:ℝ) • x) ∧ D.l x = (4:ℝ) • D.k₀ ((4:ℝ) • x) ∧
    (P.selected D hs w).g x = 1 + p.cut.χ ((4:ℝ) • x) • (D.h x - 1) ∧
    (P.selected D hs w).k x =
      Extension.Classical.project (D.g x) (p.cut.χ ((4:ℝ) • x) • D.l x) :=
  ⟨(P.selected D hs w).size,D.small_real,Cap.fields D x⟩

include hs in
theorem prepared (hp : 0 < D.d.η.toReal) :
    Continuity.Prepared P.buffer.C₀ D.d.η.toReal D.g D.k :=
  P.strip.prepared D hs hp

def graph : ForcedStrip.Phase := StripSelection.phase (P.strip.uniform D hs) B

def U := CutoffData.U P.spatial (P.graph D hs B)

local notation "F" => P.graph D hs B
local notation "S" => P.strip.uniform D hs

theorem selection (hp : 0 < D.d.η.toReal) :
    StripSelection.Result P.strip ⟨D,hp⟩ hs B :=
  StripSelection.selected _ _ _ _

theorem chart_agreement (hp : 0 < D.d.η.toReal) (w : Sphere)
    (G : CutoffData.Chart (p := p) ⟨D,hp⟩ w) :
    G.U P.spatial = fun x => P.U D hs B (x,w) :=
  ((P.selection D hs B hp).independence w G).2.2.2.2.1 _

theorem incoming (w : Sphere) :
    ((2:ℝ) : WithTop ℝ) < (S).S (B.Q w) ∧
    (∀ y, (F).f w (-2,y) = -2) ∧
    ∀ z ∈ box 2, 0 < (F).dt w z ∧ |(F).f w z - z.1| ≤ 1/4 :=
  ⟨((S).member _ (B.orthogonal w)).later,((F).pre w).start,fun z hz =>
    ⟨((F).pre w).positive z hz,((S).conclusions.caps _ (B.orthogonal w) z hz).2.1⟩⟩

theorem inverse (w : Sphere) {z : Label} (hz : z ∈ box 2) :
    (F).u (euclideanOperator (B.Q w) (Φ ((F).f w) z),w) = z.1 :=
  (F).u_X w hz

theorem margin (w : Sphere) : ball (0:Ambient) (7/4) ⊆ (F).inside w :=
  StripSelection.ball_subset _ _ _

theorem joint : ContMDiffOn (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
    (F).u (F).interiorSet :=
  StripSelection.smooth_joint _ _

theorem inverse_agreement (B' : Frame) (w : Sphere) {x : Ambient} (hx : x ∈ (F).S w) :
    (F).u (x,w) = (P.graph D hs B').u (x,w) :=
  StripSelection.axes_phase S B (B'.orthogonal w) (B'.last w) hx

theorem formula (x : Ambient) (w : Sphere) :
    P.U D hs B (x,w) = ⟪x,w.val⟫ + P.spatial.φ x * ((F).u (x,w) - ⟪x,w.val⟫) :=
  CutoffData.U_formula _ _ (P.margin D hs B w) _

theorem exterior {x : Ambient} (hx : 3/2 ≤ ‖x‖) (w : Sphere) :
    P.U D hs B (x,w) = ⟪x,w.val⟫ :=
  CutoffData.U_exterior _ _ hx

theorem independent (B' : Frame) : P.U D hs B = P.U D hs B' := by
  funext ⟨x,w⟩
  by_cases hx : 3/2 ≤ ‖x‖
  · rw [P.exterior D hs B hx,P.exterior D hs B' hx]
  have hi := P.margin D hs B w (mem_ball_zero_iff.mpr (show ‖x‖ < 7/4 by linarith))
  rw [P.formula,P.formula,P.inverse_agreement D hs B B' w hi.1]

theorem smooth : ContMDiff (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ (P.U D hs B) :=
  SelectedCutoff.smooth _ _ _

/-- The extended inverse, even outside the finite strip, is affine at size zero. -/
theorem affine_inverse (hz : D.d.η.toReal = 0) : (F).u = Inversion.flat := by
  funext ⟨x,w⟩
  let V := (S).member (B.Q w) (B.orthogonal w)
  let v := euclideanOperator (B.Q w)ᵀ x
  have ht : (vertical v : WithTop ℝ) < (S).S (B.Q w) := by
    rw [(V.zero hz).1]
    exact WithTop.coe_lt_top _
  have hh : GraphExtension.plus V.graph.solution.f (vertical v,horizontal v) = vertical v := by
    rcases lt_or_ge (vertical v) (-2) with h|h
    · exact GraphExtension.below h _
    rw [GraphExtension.plus_at h]
    exact (V.zero hz).2 _ ⟨h,ht⟩ _
  have he := Strip.Charts.identity V.graph ht (horizontal v)
  rw [Φ,hh,Parabolic.Graph.point_split] at he
  exact he.trans ((F).height w x)

theorem affine (hz : D.d.η.toReal = 0) :
    (∀ w z, z ∈ box 2 → (F).f w z = z.1) ∧ P.U D hs B = Inversion.flat := by
  constructor
  · intro w z h
    let V := (S).member (B.Q w) (B.orthogonal w)
    exact (V.zero hz).2 z.1 ⟨h.1.1,(WithTop.coe_le_coe.mpr h.1.2).trans_lt V.later⟩ z.2
  funext ⟨x,w⟩
  rw [P.formula,P.affine_inverse D hs B hz]
  simp [Inversion.flat]

end Choices
end Curvature.Optical.PreparedInitial.Seed
