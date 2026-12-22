import Curvature.Initial.SelectedGeometry.Parameters
import Curvature.Initial.SelectedSeed

/-!
# Selected auxiliary geometry and physical seed, `st:initial-bounds:selected-phase:geometry`
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedGeometry
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient Label Plane)
open Inversion (Seed Sign)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open CutoffData (U R)
open NormalPacket (Member)
open ForcedStrip (Datum)
open SelectedCartesian (da dN dTheta)
open ShellPointwise (errors gradLength dPa)
open Continuity (dV)
open Bounds (GraphData)
open SelectedGraphs (Constants Ready)
open PacketInput (Base Input)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {P : Preparation p}
    {φ : CutoffData.Spatial} {D : CutoffInput p} {S : Member P D} {B : Frame}

open Inversion (q)
open Cap.Outer (Chosen)

variable {a : CutoffData.Choices p} (W : PhysicalSeed.Choice a φ)
    (L : Constants W.strip φ)

variable (D : CutoffInput p) (h : D.d.η.toReal ∈ Ioc (0:ℝ) (parameters W L).ε₀) (B : Frame)

/-- Both conclusions concern the identical global function. The
packet and the seed have different metric arguments. -/
structure Result : Prop where
  normalized : Annulus.Defects.Conclusion D W.strip.Cdata W.strip.T
  auxiliary : Local.SmoothData D.g D.k
  joined : Local.SmoothData D.h D.l
  selection : StripSelection.Result W.strip ⟨D,h.1⟩
    ((h.2.trans (seed_threshold W L)).trans W.below) B
  packet : ∃ J : Input (parameters W L) D.d.η.toReal,
    J.g = D.g ∧ J.u = seed W L D h B
  positive : ∀ σ : Sign, ∀ w : Sphere, ∀ x : Space,
    1/2 ≤ ⟪w.val,q (seed W L D h B) σ (x,w)⟫
  physical : PhysicalSeed.Result D.h D.g (seed W L D h B) (W.C * D.d.η.toReal)

theorem result : Result W L D h B where
  normalized := W.strip.normalized D
  auxiliary := (show Chosen D D.g D.k from .inr ⟨rfl,rfl⟩).data.1
  joined := (show Chosen D D.h D.l from .inl ⟨rfl,rfl⟩).data.1
  selection := W.selection D (h.2.trans (seed_threshold W L)) B h.1
  packet := ⟨input W L D h B,rfl,rfl⟩
  positive := SelectedBase.sign_inner (physical W L D h B)
  physical := physical W L D h B

/-- A common parameter choice for any further use of these strip
witnesses. The two positive ordered scalar bounds are internal to it. -/
theorem uniform (W : PhysicalSeed.Choice a φ) :
    ∃ L : Constants W.strip φ, ∀ (D : CutoffInput p)
      (h : D.d.η.toReal ∈ Ioc (0:ℝ) (parameters W L).ε₀) (B : Frame), Result W L D h B := by
  obtain ⟨L⟩ := SelectedGraphs.constants W.strip φ
  exact ⟨L,result W L⟩

theorem geometry (a : CutoffData.Choices p) (φ : CutoffData.Spatial)
    (_spectral : Heat.Bands.Cutoff) (β : ℝ) (_hβ : β ∈ Ioo (0:ℝ) (1/2)) :
    ∃ (W : PhysicalSeed.Choice a φ) (L : Constants W.strip φ),
      1 ≤ (parameters W L).C ∧ (parameters W L).ε₀ ∈ Ioc (0:ℝ) 1 ∧
        (parameters W L).C * (parameters W L).ε₀ ≤ 1/8 ∧
      ∀ (D : CutoffInput p) (h : D.d.η.toReal ∈ Ioc (0:ℝ) (parameters W L).ε₀)
        (B : Frame), Result W L D h B := by
  obtain ⟨W⟩ := PhysicalSeed.exists_choice a φ
  obtain ⟨L,hr⟩ := uniform W
  exact ⟨W,L,(parameters W L).one,(parameters W L).range,(parameters W L).small,hr⟩

end Curvature.Initial.SelectedGeometry
