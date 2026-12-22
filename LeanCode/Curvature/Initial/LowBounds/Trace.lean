import Curvature.Initial.LowBounds.Derivative

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LowBounds
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  gradA cartesian scalarGrad Na projection covVector length frame)
open SpatialBounds (partialLength vLength vSharp DqLength NvLength thetaSize firstLength secondLength)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open ForcedStrip (Phase Low)
open ForcedStrip.Norms (stripLp stripSup leafLp timeSup mixedLp mixedH magnitude)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open FirstOrder.Metric (metricCost metricCost_nonneg)
open Sobolev (classicalGradient)
open Incoming (split)

def traceCost (C CL : ℝ) := 8 * metricCost C + CL + CL

def driftCost (C CL CG : ℝ) :=
  2 * (3 * CG + 2 * CL) + derivativeCost * (8 * traceCost C CL)

def horizontalSize (F : Phase) (g : Field) (w : Sphere) :=
  (⨆ z ∈ box 2, ‖components F g w z‖ₑ) +
    timeSup (fun s => eLpNorm (classicalGradient (fun z => components F g w (s,z))) 2 volume)

variable {C ε d CL CG : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))
local notation "Q" => F.Q w
local notation "R" => euclideanOperator (F.Q w)
local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "N'" => Parabolic.Graph.normal g' f'
local notation "a'" => Continuity.a g' f' dt'
local notation "π'" => projection g' f'
local notation "σ'" => SpatialBounds.Bounds 2 c' (F.Q w) g f' dt' ε d CL CG


open NormalLapseEstimate (W)
open LapseCoefficients (sample sample_mem sample_smooth sample_bound W_nonneg)
local notation "ω" => W c' g' f' dt'
local notation "V" => F.drift g w
variable {s : ℝ} (hs : s ∈ times 2) (y : Plane)
local notation "X" => F.X w (s,y)

include H hs in
theorem data_trace (h : σ') :
    eLpNorm (fun z => ω (s,z)) 2 (Continuity.area g' f' s) ≤
      ENNReal.ofReal (traceCost C CL * ε) := by
  let G := fun z => partialLength g' (Φ f' (s,z))
  let T := fun z => thetaSize c' g' f' dt' (s,z)
  let A := fun z => vLength c' g' f' dt' (s,z)
  let μ := Continuity.area g' f' s
  have hc : Continuous G :=
    (PrefixTilt.partial_continuous H.measures.metric).comp
      (LapseCoefficients.point_smooth H hs).continuous
  have ht : Continuous T :=
    Parabolic.Graph.slice_continuous (LapseRecovery.theta_continuous H.toNormalizedPrefix) hs
  have ha : Continuous A :=
    Parabolic.Graph.slice_continuous (LapseRecovery.v_continuous (LapseBridge.chart H) H.prefix) hs
  have hh := h.norms.first
  unfold SpatialBounds.firstSum at hh
  have hb : eLpNorm G 2 μ ≤ ENNReal.ofReal (8 * metricCost C * ε) := by
    refine (FirstOrder.leaf_upper H.measures hs (by norm_num : (1:ℝ≥0∞) ≤ 2) G).trans
      ((mul_le_mul_right (PrefixTilt.metric_trace H.toNormalizedPrefix (.inl rfl) hs) _).trans_eq ?_)
    rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (metricCost_nonneg C)]
  have he₁ : eLpNorm T 2 μ ≤ ENNReal.ofReal (CL * ε) :=
    (le_iSup₂_of_le s hs le_rfl).trans (split hh).2
  have he₂ : eLpNorm A 2 μ ≤ ENNReal.ofReal (CL * ε) :=
    (le_iSup₂_of_le s hs le_rfl).trans ((LapseRecovery.M2_v H.toNormalizedPrefix).trans
      (split (split (split (split hh).1).1).1).2)
  change eLpNorm (G + T + A) 2 μ ≤ _
  refine (eLpNorm_add_le (hc.add ht).aestronglyMeasurable ha.aestronglyMeasurable
    (by norm_num)).trans ((add_le_add
      ((eLpNorm_add_le hc.aestronglyMeasurable ht.aestronglyMeasurable
        (by norm_num)).trans (add_le_add hb he₁)) he₂).trans_eq ?_)
  have hp := metricCost_nonneg C
  have hl := h.local_positive
  have he₀ := h.size_nonnegative
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),traceCost,add_mul,add_mul]

include H he

theorem drift (h : σ') :
    Low.driftSize F g w ≤ ENNReal.ofReal (driftCost C CL CG * ε) := by
  have hp := metricCost_nonneg C
  have hl := h.local_positive
  have hg := h.geometric_positive
  have he₀ := h.size_nonnegative
  have hτ : 0 ≤ traceCost C CL := by unfold traceCost; positivity
  have hd := derivativeCost_nonneg
  have hu : stripSup F w (Low.vectorSize g V) ≤ ENNReal.ofReal (2 * (3 * CG + 2 * CL) * ε) := by
    refine iSup₂_le ?_
    rintro _ ⟨z,hz,rfl⟩
    rw [Low.vectorSize,← ofReal_norm,Real.norm_of_nonneg (show 0 ≤ length (g (F.X w z)) (V (F.X w z)) from Real.sqrt_nonneg _),mul_assoc]
    exact ENNReal.ofReal_le_ofReal ((length_le (H.prepared.bounds _) _).trans
      (mul_le_mul_of_nonneg_left (velocity_small H he h hz) (by norm_num)))
  rw [driftCost,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add hu (iSup₂_le fun t ht => ?_)
  change leafLp F g w t 2 (F.vectorPLength g w V) ≤ _
  rw [leafLp,area_eq H he ht]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := derivativeCost) (g := fun z => ω (t,z))
    (.of_forall fun z => ?_) 2).trans ?_
  · change ‖F.vectorPLength g w V (F.X w (t,z))‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ F.vectorPLength g w V (F.X w (t,z)) from Real.sqrt_nonneg _),Real.norm_of_nonneg (W_nonneg H (s := t) z)]
    exact leaf_bound H he ht z
  rw [mul_assoc,mul_assoc,ENNReal.ofReal_mul hd,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  exact mul_le_mul_right ((data_trace H ht h).trans (le_mul_of_one_le_left zero_le (by norm_num))) _

theorem horizontal (h : σ') :
    horizontalSize F g w ≤ ENNReal.ofReal (driftCost C CL CG * ε) := by
  have hp := metricCost_nonneg C
  have hl := h.local_positive
  have hg := h.geometric_positive
  have he₀ := h.size_nonnegative
  have hτ : 0 ≤ traceCost C CL := by unfold traceCost; positivity
  have hd := derivativeCost_nonneg
  rw [driftCost,add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (iSup₂_le fun z hz => ?_) (iSup₂_le fun t ht => ?_)
  · rw [← ofReal_norm,mul_assoc]
    exact ENNReal.ofReal_le_ofReal (((foot_le F w _).trans (velocity_small H he h hz)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := derivativeCost) (g := fun z => ω (t,z))
    (.of_forall fun z => ?_) 2).trans ?_
  · rw [Real.norm_of_nonneg (W_nonneg H (s := t) z)]
    exact plane_bound H he ht z
  rw [mul_assoc,mul_assoc,ENNReal.ofReal_mul hd,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul_right ((FirstOrder.leaf_lower H.measures ht (by norm_num) _).trans
    (mul_le_mul_right (data_trace H ht h) _)) _

end Curvature.Initial.LowBounds
