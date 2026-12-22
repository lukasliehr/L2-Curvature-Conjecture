import Curvature.Initial.NormalLapseEstimate.Scalar
import Curvature.Initial.NormalLapseEstimate.Coefficients
import Curvature.Initial.NormalLapseRecovery

/-!
# Uniform constants for the differentiated estimate

The fixed costs are chosen before the trial, the data and the
upper time. The threshold enforces the smallness test on the
resolvent and absorbs the trace contribution in the same energy.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


def scalarCost (C CD : ℝ) :=
  32 * sizeCost C + (Sharp.PlaneSobolev.C (1/2) * (scalarFactor * (6 * sizeCost C)) * highCost C +
    (4 * IncomingCoefficients.constant C * sizeCost C +
      2 * (CD * volumeCost + 2 * CD * sizeCost C)))

def fluxCost (C CD : ℝ) :=
  2 * ((2 * FluxDerivative.constant +
    Sharp.PlaneSobolev.C (1/2) * (FluxDerivative.constant * (4 * sizeCost C + 1))) * sizeCost C +
    FluxDerivative.constant * (CD * volumeCost))

def sourceCost (C CD : ℝ) := 1 + scalarCost C CD + fluxCost C CD

def iteration (C CD : ℝ) := BranchEnergy.constant * sourceCost C CD

def constant (C CD : ℝ) := 2 * iteration C CD * NormalLapseRecovery.constant C

def threshold (C CD : ℝ) :=
  min 1 (min (BranchEnergy.threshold / coeffCost C) (constant C CD)⁻¹)

theorem threshold_le (C CD : ℝ) : threshold C CD ≤ 1 := min_le_left ..

variable (C : ℝ) {CD : ℝ} (hCD : 1 ≤ CD)
include hCD

theorem scalarCost_nonneg : 0 ≤ scalarCost C CD := by
  have ht := PlanarMultipliers.four_pos
  have hs := sizeCost_nonneg C
  have hf := scalarFactor_nonneg
  have hh := highCost_nonneg C
  have hb := IncomingCoefficients.constant_one C
  have hv := volumeCost_nonneg
  unfold scalarCost
  positivity

theorem fluxCost_nonneg : 0 ≤ fluxCost C CD := by
  have ht := PlanarMultipliers.four_pos
  have hs := sizeCost_nonneg C
  have hf := FluxDerivative.constant_one
  have hv := volumeCost_nonneg
  unfold fluxCost
  positivity

theorem sourceCost_one : 1 ≤ sourceCost C CD := by
  unfold sourceCost
  linarith only [scalarCost_nonneg C hCD,fluxCost_nonneg C hCD]

theorem iteration_one : 1 ≤ iteration C CD :=
  one_le_mul_of_one_le_of_one_le BranchEnergy.constant_one (sourceCost_one C hCD)

theorem constant_one : 1 ≤ constant C CD :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one_le_two (iteration_one C hCD))
    (NormalLapseRecovery.one C)

theorem threshold_pos : 0 < threshold C CD :=
  lt_min one_pos (lt_min (div_pos BranchEnergy.threshold_pos (coeffCost_pos C))
    (inv_pos.mpr (zero_lt_one.trans_le (constant_one C hCD))))

end Curvature.Initial.NormalLapseEstimate
