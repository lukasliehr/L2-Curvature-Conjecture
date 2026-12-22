import Curvature.Initial.PhysicalSeed
import Curvature.Initial.SelectedGeometry.Packet

/-!
# Choosing the packet parameters for the same graph as the physical seed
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

variable {a : CutoffData.Choices p} (W : PhysicalSeed.Choice a φ)
    (L : Constants W.strip φ)

def cost := max W.C (SelectedErrors.budget L.scale)

theorem one : 1 ≤ cost W L := W.one.trans (le_max_left ..)

def threshold := min W.εS (min L.threshold (8 * cost W L)⁻¹)

theorem threshold_mem : threshold W L ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min W.positive (lt_min L.positive (inv_pos.mpr
    (mul_pos (by norm_num) (zero_lt_one.trans_le (one W L))))),(min_le_left ..).trans W.unit⟩

theorem small : cost W L * threshold W L ≤ 1/8 := by
  have hh : threshold W L ≤ (8 * cost W L)⁻¹ := (min_le_right ..).trans (min_le_right ..)
  have hc := one W L
  rw [← one_div,le_div_iff₀ (by positivity)] at hh
  linarith only [hh]

def parameters : PacketInput.Parameters :=
  ⟨cost W L,threshold W L,one W L,threshold_mem W L,small W L⟩

theorem seed_threshold : (parameters W L).ε₀ ≤ W.εS := min_le_left ..
theorem graph_threshold : (parameters W L).ε₀ ≤ L.threshold :=
  (min_le_right ..).trans (min_le_left ..)

variable (D : CutoffInput p) (h : D.d.η.toReal ∈ Ioc (0:ℝ) (parameters W L).ε₀) (B : Frame)

def family := W.family D (h.2.trans (seed_threshold W L))
def seed := W.seed D (h.2.trans (seed_threshold W L)) B

theorem ready : Ready L D (family W L D h) B :=
  SelectedGraphs.ready L D _ B h.1 (h.2.trans (graph_threshold W L))

theorem physical : PhysicalSeed.Result D.h D.g (seed W L D h B) (W.C * D.d.η.toReal) :=
  W.positive_input D (h.2.trans (seed_threshold W L)) B h.1

def input : Input (parameters W L) D.d.η.toReal :=
  packet (ready W L D h B) (parameters W L) (physical W L D h B) h
    (le_max_left ..) (le_max_right ..)

theorem input_g : (input W L D h B).g = D.g := rfl
theorem input_u : (input W L D h B).u = seed W L D h B := rfl
theorem input_graph :
    (input W L D h B).graph = (ready W L D h B).auxiliary := rfl

end Curvature.Initial.SelectedGeometry
