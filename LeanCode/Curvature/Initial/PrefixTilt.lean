import Curvature.Initial.PrefixTilt.Pointwise

/-!
# Tilt and connection from spatial norms

Lemma `st:PI-regx:forced-strip:tilt`. One constant is fixed
before the data, the graph, and its upper time. All derivative
norms use the prescribed prefix jets. The frame component
bound uses the original axes. The connection trace estimate
uses the actual area on each closed leaf.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixTilt
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength)
open SpatialBounds (thetaSize firstLength secondLength normalError partialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open FirstOrder.Metric (metricCost metricCost_nonneg)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open SpatialBounds (geometricSum metricSup)

def geometricK (C : ℝ) :=
  pointK C + pointK C + 36 * entriesK C + ENNReal.ofReal (axisCost C) +
    ENNReal.ofReal (axisCost C) + ENNReal.ofReal (axisCost C)

theorem geometricK_finite (C : ℝ) : geometricK C < ⊤ := by
  have hp := pointK_finite C
  have he := entriesK_finite C
  unfold geometricK
  finiteness

def constant (C : ℝ) : ℝ := max (connectionCost C) (max (geometricK C).toReal (2 * axisCost C))

theorem connection_le (C : ℝ) : connectionCost C ≤ constant C := le_max_left ..

theorem constant_one (C : ℝ) : 1 ≤ constant C :=
  (by norm_num : (1:ℝ) ≤ 450000).trans ((base_le C).trans (connection_le C))

theorem axis_le (C : ℝ) : axisCost C ≤ constant C :=
  (le_mul_of_one_le_left (axisCost_nonneg C) (by norm_num : (1:ℝ) ≤ 2)).trans
    ((le_max_right ..).trans (le_max_right ..))

theorem geometric_le (C : ℝ) : geometricK C ≤ ENNReal.ofReal (constant C) :=
  (ENNReal.le_ofReal_iff_toReal_le (geometricK_finite C).ne
    (zero_le_one.trans (constant_one C))).mpr ((le_max_left ..).trans (le_max_right ..))

variable (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "t₀" => H.prefix.cap
local notation "τ" => T b H.prefix.cap ε (rotate Q g) u.solution.f u.solution.dt
include H

theorem geometric :
    geometricSum b t₀ Q g f' dt' ≤ ENNReal.ofReal (constant C) * τ := by
  refine le_trans ?_ (mul_le_mul_left (geometric_le C) τ)
  rw [geometricK,add_mul,add_mul,add_mul,add_mul,add_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (first_two H) (second_two H)) (first_four H)) (component_bound H))
      (normal_bound H)) (metric_bound H)

theorem horizontal :
    metricSup g' f' b + slopeSup b f' ≤ ENNReal.ofReal (constant C) * τ := by
  refine (add_le_add (metric_bound H) (horizontal_bound H)).trans ?_
  rw [← add_mul,← ENNReal.ofReal_add (axisCost_nonneg C) (axisCost_nonneg C),← two_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (show 2 * axisCost C ≤ constant C from
    (le_max_right ..).trans (le_max_right ..))) _

theorem estimate : Result b t₀ ε Q g f' dt' (constant C) := by
  have hh := mul_le_mul_of_nonneg_right (axis_le C) (show 0 ≤ (τ).toReal from ENNReal.toReal_nonneg)
  refine ⟨size_finite H,geometric H,horizontal H,fun w _ => euclidean H.measures _ _,
    fun _ hw => (pointwise H hw).normal.trans hh,fun _ hw => (pointwise H hw).slope.trans hh,
    fun _ hw => (pointwise H hw).metric.trans hh,fun i _ hw => ((pointwise H hw).component i).trans hh,
    fun w hw => ?_,?_,fun p hp => ?_,fun p hp => ?_⟩
  · exact (connection H w hw).trans (mul_le_mul_of_nonneg_right
      ((base_le C).trans (connection_le C)) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  · exact (connection_six H).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (connection_le C)) _)
  · exact (connection_leaves H hp).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (connection_le C)) _)
  obtain ⟨_,_,_,h,_⟩ := extension H
  rcases hp with rfl|rfl
  · simpa only [ENNReal.ofReal_ofNat] using theta_trace h H.measures H.prefix
      (by norm_num : (1:ℝ) ≤ 2)
  simpa only [ENNReal.ofReal_ofNat] using theta_trace h H.measures H.prefix
    (by norm_num : (1:ℝ) ≤ 4)

omit H in
theorem tilt (C₀ : ℝ) (_hC : 1 ≤ C₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {ε b : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
      {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
      (h : NormalizedPrefix C₀ ε g k Q u b),
      Result b h.prefix.cap ε Q g u.solution.f u.solution.dt B :=
  ⟨constant C₀,constant_one _,fun h => estimate h⟩

end Curvature.Initial.PrefixTilt
