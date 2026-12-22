import Curvature.Initial.SelectedGraphs.Directional

/-!
# One graph for auxiliary and physical estimates, `st:fd089-2:selected-graphs`
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedGraphs
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Label Plane)
open Inversion (Seed)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open NormalPacket (Member)
open ForcedStrip (Datum)
open SelectedCartesian (da dN dTheta)
open ShellPointwise (errors gradLength dPa)
open Continuity (dV)
open Bounds (GraphData)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {P : Preparation p}
    {φ : CutoffData.Spatial} {D : CutoffInput p} {S : Member P D} {B : Frame}

open Constants (Cg Cm)

structure Result (D : CutoffInput p) (F : ForcedStrip.Phase) (φ : CutoffData.Spatial)
    (L : ℝ) (r : GraphData D.g (U φ F)) (R : GraphData D.h (U φ F)) : Prop where
  same : R.coords = r.coords
  metric : Annulus.Defects.comparison D.g ∧ Annulus.Defects.comparison D.h
  flat : ∀ x : Space, 1 ≤ ‖x‖ → D.g x = 1
  affine : ∀ x : Space, 3/2 ≤ ‖x‖ → ∀ w, U φ F (x,w) = ⟪x,w.val⟫
  value : ∀ x : Space, ‖x‖ ≤ 3/2 → ∀ w, |U φ F (x,w)| ≤ 13/8
  margin : ∀ w, ball (0:Space) (7/4) ⊆ F.inside w
  core : ∀ x : Space, ‖x‖ ≤ 5/4 → ∀ w, U φ F (x,w) = F.u (x,w)
  close : ∀ w x, ‖Optical.Dx (U φ F) w x - innerSL ℝ w.val‖ ≤ L*D.d.η.toReal
  small : L*D.d.η.toReal ≤ 1/4
  shell : ∀ x ∈ Cap.Outer.band, ∀ w, ∀ j ≤ 4, ∀ l ≤ 2,
    ShellRound.length (CutoffData.R F) w j l x +
    ShellRound.length (Bounds.deviation (U φ F)) w j l x ≤ L * D.d.η.toReal
  bounds : ∀ w, Directional r R w L D.d.η.toReal

namespace Ready
variable {W : Constants P φ} (h : Ready W D S B)

theorem result : Result D (phase S B) φ W.Cb h.auxiliary h.physical := by
  have hc := W.dominates.common.trans W.le_Cb
  have hh := h.buffer.phase_bounds
  refine ⟨h.same,h.metric.elliptic.symm,fun _ hx => (h.metric.outer _ hx).1,
    hh.exterior,hh.value,h.buffer.graph.inside,hh.core,
    fun w x => (h.leaves.close w x).trans (mul_le_mul_of_nonneg_right
      (W.graph_le.trans hc) h.positive.le),
    (mul_le_mul_of_nonneg_left h.small (zero_le_one.trans W.Cb_one)).trans W.small,
    ?_,h.directional⟩
  intro x hx w j hj l hl
  have hm : x ∈ OverlapCylinder.shell := ⟨hx.1,hx.2.trans (by norm_num)⟩
  refine (add_le_add (h.buffer.uncut x hm w j l hl) (h.buffer.cut x hx w j l hl)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((W.shell_le hj).trans hc) h.positive.le

end Ready

theorem uniform (P : Preparation p) (φ : CutoffData.Spatial) :
    ∃ W : Constants P φ, 1 ≤ W.Cb ∧ W.threshold ∈ Ioc (0:ℝ) P.threshold ∧
      W.Cb * W.threshold ≤ 1/4 ∧
      ∀ D : CutoffInput p, 0 < D.d.η.toReal → D.d.η.toReal ≤ W.threshold →
        ∀ (S : Member P D) (B : Frame), ∃ r R, Result D (phase S B) φ W.Cb r R := by
  obtain ⟨W⟩ := constants P φ
  exact ⟨W,W.Cb_one,⟨W.positive,W.below⟩,W.small,fun D hp hs S B =>
    ⟨_,_,(ready W D S B hp hs).result⟩⟩

theorem selected (a : CutoffData.Choices p) (φ : CutoffData.Spatial) :
    ∃ P : Preparation p, P.dyadic = a.dyadic ∧ ∃ L : ℝ, 1 ≤ L ∧ ∃ δ ∈ Ioc (0:ℝ) P.threshold,
      L * δ ≤ 1/4 ∧ ∀ (D : CutoffData.Datum p) (_ : D.val.d.η.toReal ≤ δ)
        (hs : D.val.d.η.toReal ≤ P.threshold) (B : Frame), ∃ r R,
          Result D.val (phase (P.uniform D.val hs) B) φ L r R := by
  obtain ⟨P,hP,_⟩ := SelectedStrip.of_cutoff a
  obtain ⟨W,hL,hδ,hb,hr⟩ := uniform P φ
  exact ⟨P,hP,W.Cb,hL,W.threshold,hδ,hb,fun D hs hd B => hr _ D.property hs (P.uniform _ hd) B⟩

end Curvature.Initial.SelectedGraphs
