import Curvature.Initial.StripInputs.Calculus
import Curvature.Initial.NormalPacket

/-!
# Constants and thresholds chosen before the cutoff input
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripInputs
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open ForcedStrip (Types S1 S2 S3 Low Inputs Datum)
open Parabolic.Graph (Field)
open NormalPacket (Member Statement)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {CS Cq CL L J ε : ℝ} {g k : Field}

variable (P : Preparation p) (R : Types)

/-- The input field and estimates all refer to the same member
of the selected family, in any system of horizontal frames. -/
def Result (P : Preparation p) (R : Types) (CL εa : ℝ) :=
  ∀ D : CutoffInput p, 0 < D.d.η.toReal → D.d.η.toReal ≤ εa →
    ∀ (U : Member P D) (B : Frame), Datum R CL D.d.η.toReal D.g D.k (phase U B)

def cutoff (P : Preparation p) (CL δ : ℝ) :=
  min δ (min (StripParabolic.smallness P.Cp / P.D₀^2) (1/(4*CL)))

theorem cutoff_pos {δ : ℝ} (h : 1 ≤ CL) (hd : 0 < δ) : 0 < cutoff P CL δ := by
  have hc := zero_lt_one.trans_le h
  have hp := zero_lt_one.trans_le P.witness.D_one
  have hs := (StripParabolic.smallness_mem P.Cp).1
  unfold cutoff
  positivity

theorem cutoff_bounds {δ : ℝ} (h : 1 ≤ CL) (hd : δ ≤ P.threshold) :
    cutoff P CL δ ≤ P.threshold ∧ cutoff P CL δ ≤ 1 ∧ CL * cutoff P CL δ ≤ 1/4 := by
  have he := (min_le_left δ _ : cutoff P CL δ ≤ δ).trans hd
  refine ⟨he,(P.bounds he).2.1,?_⟩
  have hc := zero_lt_one.trans_le h
  have hh : cutoff P CL δ ≤ 1/(4*CL) := (min_le_right ..).trans (min_le_right ..)
  rw [le_div_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem cutoff_small {δ : ℝ} (hs : ε ≤ cutoff P CL δ) :
    ε ≤ δ ∧ P.D₀^2 * ε ≤ StripParabolic.smallness P.Cp := by
  have hp := zero_lt_one.trans_le P.witness.D_one
  obtain ⟨ha,hb⟩ := le_min_iff.mp hs
  exact ⟨ha,(le_div_iff₀' (by positivity)).mp (le_min_iff.mp hb).1⟩

theorem witnesses :
    ∃ CS : ℝ, 1 ≤ CS ∧ ∃ Cq : ℝ, 1 ≤ Cq ∧ ∃ δ ∈ Ioc (0:ℝ) P.threshold,
      ∀ D : CutoffInput p, 0 < D.d.η.toReal → D.d.η.toReal ≤ δ →
        S1 CS D.d.η.toReal D.g D.k ∧ ∀ U : Member P D, Statement P D U Cq := by
  obtain ⟨CS,hCS,ha⟩ := P.angular
  obtain ⟨Cq,hCq,δ,hδ,hq⟩ := NormalPacket.uniform P
  exact ⟨CS,hCS,Cq,hCq,δ,hδ,fun D hp hs =>
    ⟨ha D (hs.trans hδ.2) hp,hq D hs⟩⟩

end Curvature.Initial.StripInputs
