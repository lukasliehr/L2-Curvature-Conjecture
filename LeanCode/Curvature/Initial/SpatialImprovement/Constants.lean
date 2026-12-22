import Curvature.Initial.SpatialImprovement.Arithmetic
import Curvature.Initial.IncomingAll
import Curvature.Initial.TrialCurvature
import Curvature.Initial.HeatRecovery.Constants
import Curvature.Initial.PrefixGeometry

/-!
# Common constants for the normalized prefix

For `st:PI-regx:forced-strip:improve`, intersect the three input
thresholds before fixing the bootstrap parameter. The geometric
thresholds are imposed after choosing both output constants.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SpatialImprovement
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box frame Prepared)
open RicciCoordinates (Mat form field)
open Local (rotate)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


open Parabolic.Continuation

def constant (C CD : ℝ) :=
  IncomingAll.constant C + TrialCurvature.constant C + HeatRecovery.constant C CD

def threshold (C CD : ℝ) :=
  min 1 (min (TrialCurvature.threshold C) (HeatRecovery.threshold C CD))

theorem incoming_le (C CD : ℝ) : IncomingAll.constant C ≤ constant C CD := by
  unfold constant
  linarith only [TrialCurvature.constant_one C,HeatRecovery.constant_one C CD]

theorem constant_one (C CD : ℝ) : 1 ≤ constant C CD :=
  (IncomingAll.constant_one C).trans (incoming_le ..)

theorem heat_curvature_le (C CD : ℝ) :
    HeatRecovery.constant C CD + TrialCurvature.constant C ≤ constant C CD := by
  unfold constant
  linarith only [IncomingAll.constant_one C]

theorem heat_le (C CD : ℝ) : HeatRecovery.constant C CD ≤ constant C CD :=
  (le_add_of_nonneg_right (zero_le_one.trans (TrialCurvature.constant_one C))).trans
    (heat_curvature_le ..)

theorem curvature_le (C CD : ℝ) : TrialCurvature.constant C ≤ constant C CD :=
  (le_add_of_nonneg_left (zero_le_one.trans (HeatRecovery.constant_one C CD))).trans
    (heat_curvature_le ..)

theorem threshold_pos (C : ℝ) {CD : ℝ} (hd : 1 ≤ CD) : 0 < threshold C CD :=
  lt_min one_pos (lt_min (TrialCurvature.threshold_mem C).1 (HeatRecovery.threshold_pos C hd))

def smallness (d τ CL CG : ℝ) :=
  min (min (d^5)⁻¹ (τ/d^2))
    (min 1 (min (min (Threshold.ε / 2) (1/4) / CG) ((1/8)/CL)))

variable {d τ CL CG ε : ℝ}

theorem smallness_mem (hd : 1 ≤ d) (ht : 0 < τ) (hl : 1 ≤ CL) (hg : 1 ≤ CG) :
    smallness d τ CL CG ∈ Ioc (0:ℝ) 1 := by
  refine ⟨?_,(min_le_right ..).trans (min_le_left ..)⟩
  have he := Threshold.positive
  unfold smallness
  positivity

theorem geometric_small (d τ CL : ℝ) (hg : 1 ≤ CG) :
    CG * smallness d τ CL CG ≤ min (Threshold.ε / 2) (1/4) := by
  rw [mul_comm]
  exact (le_div_iff₀ (zero_lt_one.trans_le hg)).mp
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))

theorem local_small (d τ CG : ℝ) (hl : 1 ≤ CL) :
    CL * smallness d τ CL CG ≤ 1/8 := by
  rw [mul_comm]
  exact (le_div_iff₀ (zero_lt_one.trans_le hl)).mp
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))

theorem input_small (hd : 1 ≤ d) (he : ε ≤ smallness d τ CL CG) :
    ε ≤ (d^5)⁻¹ ∧ d^2 * ε ≤ τ := by
  obtain ⟨ha,hb⟩ := le_min_iff.mp (le_min_iff.mp he).1
  exact ⟨ha,(mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hb)⟩

end Curvature.Initial.SpatialImprovement
