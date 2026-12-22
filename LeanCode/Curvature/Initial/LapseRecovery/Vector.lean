import Curvature.Initial.TrialPrefix
import Curvature.Initial.PrefixTilt.Vector

/-!
# Tangential gradient through the closed graph

The open extension supplies a single smooth ambient vector field.
All comparisons with the prescribed graph jets use the actual
within-derivatives of the prefix, including both caps.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame length a Na gradA covVector projection
  gradLength tangentLength bulk leafSup)
open SpatialBounds (thetaSize vSharp vLength DqLength DvLength D2aLength)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c ε C : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}

def vector (c : ℝ) (g : Field) (F : Label → ℝ) (x : Ambient) :=
  Propagation.gradient c g F x - GraphExtension.Na c g F x • GraphExtension.normal c g F x

variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))

include h

theorem smooth_vector : ContDiffOn ℝ ∞ (vector c g (plus f)) (U c (plus f)) :=
  (Propagation.grad_smooth h).sub (h.smooth_Na.smul h.smooth_normal)

theorem Na_within (hw : w ∈ box b) :
    ContDiffWithinAt ℝ ∞ (Na P.cap g f dt) (box P.cap) w := by
  have hm := Continuity.box_mono P.le_cap hw
  have hn := P.smooth_normal h.prepared.metric h.prepared.positive
  have hd : ContDiffWithinAt ℝ ∞
      (fun z => Continuity.direction f dt z (Parabolic.Graph.normal g f z)) (box P.cap) w :=
    (((P.smooth_dt w hm).inv (P.positive _ hw).ne').mul
      ((P.smooth_q w hm).inner ℝ (hn w hm))).prodMk
        (Parabolic.Graph.horizontal.contDiff.comp_contDiffWithinAt (hn w hm))
  exact (P.smooth_a h.prepared.metric h.prepared.positive w hm).fderivWithin_right_apply
    hd (Continuity.box_unique P.cap_pos) (by simp) hm

theorem vector_within (hw : w ∈ box b) :
    DifferentiableWithinAt ℝ (vSharp P.cap g f dt) (box P.cap) w :=
  (Propagation.grad_within P h.prepared hw).sub
    (((Na_within h P hw).differentiableWithinAt (by simp)).smul
      ((P.smooth_normal h.prepared.metric h.prepared.positive).differentiableOn (by simp) _
        (Continuity.box_mono P.le_cap hw)))

include he

theorem vector_eq (hw : w ∈ box b) :
    vSharp P.cap g f dt w = vector c g (plus f) (Φ f w) := by
  rw [vSharp,vector,h.normal_at hw,h.Na_at P he hw,Propagation.grad_eq h P
    (by linarith [h.lower]) le_rfl he hw]

theorem cov_vector_eq (hw : w ∈ box b) (v : Ambient) :
    covVector P.cap g f dt (vSharp P.cap g f dt) w v =
      Continuity.derivative g (vector c g (plus f)) (Φ f w) v := by
  have hd := ((smooth_vector h).contDiffAt
    (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp)
  have heq : EqOn (vSharp P.cap g f dt) (vector c g (plus f) ∘ Φ f) (box b) :=
    fun _ hz => vector_eq h P he hz
  rw [covVector,P.cartesian_eq hw v hd heq (by linarith [h.lower]) (vector_within h P hw),
    vector_eq h P he hw,Propagation.christ_eq h]
  rfl

theorem derivative_q (hw : w ∈ box b) (v : Ambient) :
    Continuity.cartesian P.cap f dt (Na P.cap g f dt) v w =
      fderiv ℝ (GraphExtension.Na c g (plus f)) (Φ f w) v :=
  P.cartesian_eq hw v ((h.smooth_Na.contDiffAt
    (h.open_U.mem_nhds (h.maps_original hw))).differentiableAt (by simp))
    (fun _ hz => (h.Na_at P he hz).symm) (by linarith [h.lower])
    ((Na_within h P hw).differentiableWithinAt (by simp))

end Curvature.Initial.LapseRecovery
