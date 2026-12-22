import Curvature.Initial.LapseRecovery.Model

/-!
# Continuity of the fields on the closed slab

Continuity is obtained from the smooth extension or from the
within-derivatives of the parent slab. In particular no extension
outside the normalized prefix needs to have positive speed.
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

variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))

include h P

theorem form_continuous :
    ContinuousOn (fun z => form (g (Φ f z))) (box b) :=
  h.smooth_form.continuousOn.comp (Propagation.Norms.continuous_Φ P) h.maps_original

theorem projection_continuous {F : Label → Ambient} (hF : ContinuousOn F (box b)) :
    ContinuousOn (fun z => projection g f z (F z)) (box b) := by
  have hn := (P.smooth_normal h.prepared.metric h.prepared.positive).continuousOn.mono
    (Continuity.box_mono P.le_cap)
  exact hF.sub ((((form_continuous h P).clm_apply hn).clm_apply hF).smul hn)

theorem norm_continuous {F : Label → Ambient} (hF : ContinuousOn F (box b)) :
    ContinuousOn (fun z => length (g (Φ f z)) (F z)) (box b) :=
  (((form_continuous h P).clm_apply hF).clm_apply hF).sqrt

theorem v_continuous : ContinuousOn (vLength P.cap g f dt) (box b) :=
  norm_continuous h P (F := vSharp P.cap g f dt) fun _ hw =>
    (vector_within h P hw).continuousWithinAt.mono (Continuity.box_mono P.le_cap)

theorem q_continuous : ContinuousOn (Na P.cap g f dt) (box b) :=
  fun _ hw => (Na_within h P hw).continuousWithinAt.mono (Continuity.box_mono P.le_cap)

theorem Dq_continuous : ContinuousOn (DqLength P.cap g f dt) (box b) := by
  refine norm_continuous h P (projection_continuous h P
    (F := Continuity.scalarGrad P.cap g f dt (Na P.cap g f dt)) ?_)
  intro z hz
  have hm := Continuity.box_mono P.le_cap hz
  have hi := P.smooth_inverse h.prepared.metric h.prepared.positive
  have ha := Na_within h P hz
  have he (j : Fin 3) : ContDiffWithinAt ℝ ∞
      (Continuity.cartesian P.cap f dt (Na P.cap g f dt) (axis j)) (box P.cap) z :=
    P.smooth_jet hz ha [axis j]
  suffices hh : ContDiffWithinAt ℝ ∞ (Continuity.scalarGrad P.cap g f dt (Na P.cap g f dt))
      (box P.cap) z from hh.continuousWithinAt.mono (Continuity.box_mono P.le_cap)
  apply (contDiffWithinAt_piLp 2).mpr
  intro i
  change ContDiffWithinAt ℝ ∞ (fun w => ∑ j, (g (Φ f w))⁻¹ i j *
    Continuity.cartesian P.cap f dt (Na P.cap g f dt) (axis j) w) _ _
  exact ContDiffWithinAt.sum fun j _ =>
    (((RicciCoordinates.coord i j).contDiff.comp_contDiffOn hi) z hm).mul (he j)

include he

theorem cov_continuous {F : Label → Ambient} (hF : ContinuousOn F (box b)) :
    ContinuousOn (fun z => covVector P.cap g f dt (vSharp P.cap g f dt) z (F z)) (box b) := by
  have hc := Propagation.Norms.continuous_Φ P
  have hv := smooth_vector h
  have hd := (hv.fderiv_of_isOpen h.open_U (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).continuousOn
  have hΓ := (Propagation.connection_smooth h).continuousOn
  exact (((hd.comp hc h.maps_original).clm_apply hF).add
    (((hΓ.comp hc h.maps_original).clm_apply hF).clm_apply
      (hv.continuousOn.comp hc h.maps_original))).congr
        fun _ hz => cov_vector_eq h P he hz _

theorem Dv_continuous :
    ContinuousOn (DvLength P.cap g f dt) (box b) ∧ ContinuousOn (D2aLength P.cap g f dt) (box b) := by
  have hi (i : Fin 3) : ContinuousOn (fun z => frame (g (Φ f z)) i) (box b) :=
    (Propagation.frame_smooth h i).continuousOn.comp (Propagation.Norms.continuous_Φ P)
      h.maps_original
  have hu {A B : Label → Ambient} (hA : ContinuousOn A (box b)) (hB : ContinuousOn B (box b)) :
      ContinuousOn (fun z => SpatialBounds.Dv P.cap g f dt z (A z) (B z)) (box b) :=
    ((form_continuous h P).clm_apply (cov_continuous h P he hA)).clm_apply hB
  refine ⟨?_,?_⟩
  · exact (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => (hu (hi i) (hi j)).pow 2).sqrt
  exact (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (hu (projection_continuous h P (hi i))
      (projection_continuous h P (hi j))).pow 2).sqrt

end Curvature.Initial.LapseRecovery
