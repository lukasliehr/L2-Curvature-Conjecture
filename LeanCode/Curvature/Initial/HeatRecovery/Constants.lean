import Curvature.Initial.HeatRecovery.Recovery
import Curvature.Initial.NormalLapseEstimate.Constants

/-!
# Uniform constants for heat recovery

For `st:fd067-2:heat-q`, take the intersection of the normal
and order-zero parabolic thresholds. The latter already enforces
the incoming smallness condition.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix bulk leafSup a gradLength tangentLength thetaLength Na tensorLength)
open SpatialBounds (thetaSize vSharp vLength DvLength DqLength D2aLength)
open NormalLapseEstimate (L R₀)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}

open SpatialBounds (NvLength)

def constant (C CD : ℝ) := allowance C (NormalLapseEstimate.constant C CD)

def threshold (C CD : ℝ) := min (StripParabolic.smallness C)
  (NormalLapseEstimate.threshold C CD)

theorem constant_one (C CD : ℝ) : 1 ≤ constant C CD := allowance_one ..

theorem threshold_le (C CD : ℝ) : threshold C CD ≤ 1 :=
  (min_le_left ..).trans (StripParabolic.smallness_mem C).2

theorem threshold_pos (C : ℝ) (hD : 1 ≤ CD) : 0 < threshold C CD :=
  lt_min (StripParabolic.smallness_mem C).1 (NormalLapseEstimate.threshold_pos C hD)

theorem threshold_mem (C : ℝ) (hD : 1 ≤ CD) : threshold C CD ∈ Ioc (0:ℝ) 1 :=
  ⟨threshold_pos C hD,threshold_le C CD⟩

theorem terms {B : ℝ≥0∞} (h : total b c g f dt ≤ B) :
    leafSup b g f 2 (fun w => a g f dt w - 1) ≤ B ∧
    leafSup b g f 2 (gradLength c g f dt) ≤ B ∧
    bulk b g f 2 (tangentLength c g f dt) ≤ B ∧
    bulk b g f ⊤ (fun w => a g f dt w - 1) ≤ B ∧
    bulk b g f 2 (DqLength c g f dt) ≤ B ∧
    bulk b g f 2 (NvLength c g f dt) ≤ B ∧
    leafSup b g f 4 (vLength c g f dt) ≤ B ∧ bulk b g f 6 (vLength c g f dt) ≤ B := by
  unfold total deviation at h
  have split {x y : ℝ≥0∞} (hxy : x+y ≤ B) : x ≤ B ∧ y ≤ B :=
    ⟨le_self_add.trans hxy,le_add_self.trans hxy⟩
  obtain ⟨h,h₈⟩ := split h
  obtain ⟨h,h₇⟩ := split h
  obtain ⟨h,h₆⟩ := split h
  obtain ⟨h,h₅⟩ := split h
  obtain ⟨h,h₄⟩ := split h
  obtain ⟨h,h₃⟩ := split h
  obtain ⟨h₁,h₂⟩ := split h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H

theorem apply_normal (hD : 1 ≤ CD) (hs : d^2 * ε ≤ threshold C CD)
    (hn : NormalLapseEstimate.Result b c' d ε g' f' dt' (NormalLapseEstimate.constant C CD)) :
    total b c' g' f' dt' ≤ ENNReal.ofReal (constant C CD * L d ε) :=
  from_normal H (NormalLapseEstimate.constant_one C hD) (le_min_iff.mp hs).1 hn

end Curvature.Initial.HeatRecovery
