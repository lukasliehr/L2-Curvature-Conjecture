import Curvature.Initial.CartesianBuffer
import Curvature.Initial.SelectedLapse
import Curvature.Initial.SelectedTheta
import Curvature.Initial.SelectedNormal
import Curvature.Initial.ShellPointwise
import Curvature.Initial.CoreAgreement
import Curvature.Initial.ShellOuter
import Curvature.Initial.GluedLeaves

/-!
# Choosing the strip, metric and exterior constants before the input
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

structure Constants (P : Preparation p) (φ : CutoffData.Spatial) where
  buffer : CartesianBuffer.Constants P
  CL : ℝ
  δ : ℝ
  one : 1 ≤ CL
  range : δ ∈ Ioc (0:ℝ) P.threshold
  strip : StripInputs.Result P CutoffData.types CL δ

theorem constants (P : Preparation p) (φ : CutoffData.Spatial) : Nonempty (Constants P φ) := by
  obtain ⟨L,hL,δ,hδ,_,_,ht⟩ := StripInputs.uniform P CutoffData.types
  obtain ⟨W⟩ := CartesianBuffer.constants P
  exact ⟨W,L,δ,hL,hδ,ht⟩

namespace Constants
variable (W : Constants P φ)

def Cg (P : Preparation p) (φ : CutoffData.Spatial) :=
  GluedLeaves.constant P (SelectedCutoff.cost φ)

def Cm (P : Preparation p) := AuxiliaryMetric.constant P.Cdata

def common :=
  Cg P φ + ∑ j ∈ Finset.range 5, (W.buffer.C j + W.buffer.C' φ j)

theorem graph_le : Cg P φ ≤ W.common :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    add_nonneg (W.buffer.nonnegative j) (W.buffer.nonnegative' φ j))

theorem common_one : 1 ≤ W.common := (GluedLeaves.one ..).trans W.graph_le

theorem shell_le {j : ℕ} (hj : j ≤ 4) :
    W.buffer.C j + W.buffer.C' φ j ≤ W.common := by
  have hc : 0 ≤ Cg P φ := zero_le_one.trans (GluedLeaves.one ..)
  exact (Finset.single_le_sum (f := fun i => W.buffer.C i + W.buffer.C' φ i)
    (fun i _ => add_nonneg (W.buffer.nonnegative i) (W.buffer.nonnegative' φ i))
    (Finset.mem_range.mpr (by omega : j < 5))).trans (le_add_of_nonneg_left hc)

def outer := ShellOuter.constant p W.common
def point := ShellPointwise.cost W.CL W.outer
def trace := ShellPointwise.traceCost W.CL W.outer
def angular := 2 * (CoreAgreement.constant W.CL + ShellOuter.cost W.outer)
def normal := SelectedNormal.cost W.CL (Cm P) W.outer W.point
def theta := SelectedTheta.cost W.normal
def lapse := SelectedLapse.cost W.CL (Cm P) W.outer
def logCost := SelectedLog.cost W.point W.angular W.lapse

theorem outer_one : 1 ≤ W.outer := ShellOuter.constant_one ..
theorem point_one : 1 ≤ W.point := ShellPointwise.cost_one W.one _
theorem trace_one : 1 ≤ W.trace := ShellPointwise.traceCost_one W.one W.outer_one
theorem angular_one : 1 ≤ W.angular := by
  have h := ShellOuter.cost_one W.outer_one
  unfold angular
  linarith only [h,CoreAgreement.constant_one W.CL]
theorem normal_one : 1 ≤ W.normal := SelectedNormal.cost_one ..
theorem theta_one : 1 ≤ W.theta := SelectedTheta.cost_one W.normal_one
theorem lapse_one : 1 ≤ W.lapse := SelectedLapse.cost_one W.one _ _
theorem log_nonneg : 0 ≤ W.logCost := SelectedLog.cost_nonneg (zero_le_one.trans W.point_one)
  (zero_le_one.trans W.angular_one) (zero_le_one.trans W.lapse_one)

end Constants

end Curvature.Initial.SelectedGraphs
