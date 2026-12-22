import Curvature.Initial.SelectedGraphs.Budget

/-!
# A common graph in the auxiliary and physical metrics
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

structure Ready (W : Constants P φ) (D : CutoffInput p) (S : Member P D) (B : Frame) : Prop where
  positive : 0 < D.d.η.toReal
  small : D.d.η.toReal ≤ W.threshold
  strip : Datum CutoffData.types W.CL D.d.η.toReal D.g D.k (phase S B)
  metric : AuxiliaryMetric.Result D (Cm P)
  buffer : CartesianBuffer.Result (phase S B) φ (OverlapCylinder.K P) D.d.η.toReal
    W.buffer.C (W.buffer.C' φ)
  leaves : GluedLeaves.Result D.g (U φ (phase S B)) (Cg P φ) D.d.η.toReal

section
variable (W : Constants P φ) (D : CutoffInput p) (S : Member P D) (B : Frame)
local notation "F" => phase S B
local notation "V" => U φ (phase S B)
local notation "η" => D.d.η.toReal

theorem ready (hp : 0 < η) (hs : η ≤ W.threshold) : Ready W D S B := by
  obtain ⟨hl,hb,hg,_⟩ := W.le_bound hs
  exact ⟨hp,hs,W.strip D hp hl S B,
    AuxiliaryMetric.result (P.normalized D) P.one hp (hs.trans W.unit),
    W.buffer.estimates φ D hp hb S B,GluedLeaves.estimate P D S B φ hp hg⟩

end

namespace Ready

variable {W : Constants P φ} {D : CutoffInput p} {S : Member P D} {B : Frame}
    (h : Ready W D S B)
local notation "F" => phase S B
local notation "V" => U φ (phase S B)
local notation "η" => D.d.η.toReal

def auxiliary : GraphData D.g V := h.leaves.graphData B

def physical : GraphData D.h V where
  metric := h.metric.physical
  smooth := h.leaves.smooth
  regular x w := h.leaves.regular w x
  comparable := h.metric.elliptic.1
  coords := h.auxiliary.coords

theorem same : h.physical.coords = h.auxiliary.coords := rfl
theorem axes (w : Sphere) : (h.auxiliary.coords w).Q = (F).Q w := rfl
theorem axes_physical (w : Sphere) : (h.physical.coords w).Q = (F).Q w := rfl

theorem core : CoreAgreement.Match D.g F h.auxiliary.toRegular :=
  CoreAgreement.auxiliary S B φ _

theorem core_physical : CoreAgreement.Match D.g F h.physical.toRegular :=
  CoreAgreement.physical D S B φ _

include h in
theorem shell : Cap.Outer.Phase W.common η V := by
  apply ShellOuter.phase h.leaves.smooth (fun _ hx w => h.leaves.exterior w _ hx)
    (fun x w => (h.leaves.close w x).trans h.leaves.small)
  intro x hx w j hj l hl
  exact (h.buffer.cut x hx w j l hl).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (W.buffer.nonnegative j)).trans (W.shell_le hj.2)) h.positive.le)

theorem outer : ShellOuter.Control h.auxiliary.toRegular D.k W.outer η ∧
    ShellOuter.Control h.physical.toRegular D.l W.outer η :=
  ShellOuter.both W.common_one D ⟨h.positive,h.small.trans W.unit⟩ h.shell _ _

include h in
theorem second : η ≤ ForcedStrip.Second.threshold W.CL := (W.le_bound h.small).2.2.2

include h in
theorem first : η ≤ ForcedStrip.First.threshold W.CL := ForcedStrip.Second.first h.second

end Ready

end Curvature.Initial.SelectedGraphs
