import Curvature.Initial.Incoming.Tensors
import Curvature.Initial.LapseRecovery.Bulk

/-!
# Uniform constants for the incoming trial estimates

The products contain at most two fourth-power factors. At
d² ε ≤ 1 they cost a constant times d ε. The constant also
covers all Cartesian component traces.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open FirstOrder (tensorCost)

def tensor (C : ℝ) := ENNReal.ofReal (tensorCost 1 0 2 C)
def covector (C : ℝ) := ENNReal.ofReal (tensorCost 1 0 1 C)
def derivativeCost (C : ℝ) := 36 + 324 * tensor C * 128 + 24 * 128^2
def qCost (C : ℝ) := 9 + 9 * tensor C * 128
def tangentialCost (C : ℝ) := 1 + 9 * tensor C * 128
def lapseCost (C : ℝ) :=
  covector C * derivativeCost C + derivativeCost C + 3 + 128 + qCost C + tangentialCost C

def cost (C : ℝ) :=
  max 1 (max (3 * (tensor C * ENNReal.ofReal C))
    (max (5 * tensor C) (max (lapseCost C) (ENNReal.ofReal (FirstOrder.Metric.traceCost C)))))

def constant (C : ℝ) := (cost C).toReal

theorem finite (C : ℝ) : cost C < ⊤ := by
  unfold cost lapseCost covector derivativeCost qCost tangentialCost tensor
  finiteness

theorem ofReal_constant (C : ℝ) : ENNReal.ofReal (constant C) = cost C :=
  ENNReal.ofReal_toReal (finite C).ne

theorem constant_one (C : ℝ) : 1 ≤ constant C := by
  rw [← ENNReal.one_le_ofReal,ofReal_constant]
  exact le_max_left ..

theorem ofReal_cost (C t : ℝ) : ENNReal.ofReal (constant C * t) = cost C * ENNReal.ofReal t := by
  rw [ENNReal.ofReal_mul (zero_le_one.trans (constant_one C)),ofReal_constant]

theorem k_cost (C : ℝ) : 3 * (tensor C * ENNReal.ofReal C) ≤ cost C :=
  (le_max_left ..).trans (le_max_right ..)

theorem theta_cost (C : ℝ) : 5 * tensor C ≤ cost C :=
  ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)

theorem lapse_cost (C : ℝ) : lapseCost C ≤ cost C :=
  (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)).trans (le_max_right ..)

theorem metric_cost (C : ℝ) : ENNReal.ofReal (FirstOrder.Metric.traceCost C) ≤ cost C :=
  (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)).trans (le_max_right ..)

theorem trace_cost (C : ℝ) : covector C * derivativeCost C ≤ cost C := by
  have he := split (split (split (split (split (lapse_cost C)).1).1).1).1
  exact he.1

theorem tensor_cost (C : ℝ) : tensor C ≤ cost C :=
  (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0∞) ≤ 5)).trans (theta_cost C)

section Arithmetic
variable {X Y Z W : ℝ≥0∞} {C : ℝ}
    (ht : X ≤ W) (hs : W ≤ 1) (hm : Y ≤ tensor C) (hn : Z ≤ 128 * W)
include ht hs hm hn

theorem derivative_arithmetic :
    36*X + 324*Y*Z + 24*Z^2 ≤ derivativeCost C * W := by
  have he : Z^2 ≤ 128^2 * W :=
    (ENNReal.pow_le_pow_left hn).trans (by
      rw [mul_pow,sq W]
      exact mul_le_mul_right (mul_le_of_le_one_left zero_le hs) _)
  exact (add_le_add (add_le_add (mul_le_mul_right ht _)
    (mul_le_mul' (mul_le_mul_right hm _) hn)) (mul_le_mul_right he _)).trans_eq
      (by unfold derivativeCost; ring)

omit hs in
theorem q_arithmetic : 9*X + 9*Y*Z ≤ qCost C * W :=
  (add_le_add (mul_le_mul_right ht _) (mul_le_mul' (mul_le_mul_right hm _) hn)).trans_eq
    (by unfold qCost; ring)

omit hs in
theorem tangential_arithmetic : X + 9*Y*Z ≤ tangentialCost C * W :=
  (add_le_add ht (mul_le_mul' (mul_le_mul_right hm _) hn)).trans_eq
    (by unfold tangentialCost; ring)

end Arithmetic

end Curvature.Initial.Incoming
