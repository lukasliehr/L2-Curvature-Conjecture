import Curvature.Initial.LowConnection.Pointwise
import Curvature.Initial.TrialCurvature.Volume.Continuity

/-!
# Ambient norms of the Christoffel symbols

The fourth power estimate comes from the metric trace bound after an
orthogonal change of variables. In the derivative estimate the square of
the first derivative costs a second power of the data size.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LowConnection
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open RicciCoordinates (Γ part)
open Sobolev (axis classicalGradient)
open Local (rotate)
open Continuity (times box Prepared)
open ForcedStrip (Low Phase)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open FirstOrder.Metric (metricCost metricCost_nonneg)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}

variable (H : TrialPrefix C ε g k (F.Q w) u 2 d)
include H

theorem fourth :
    eLpNorm (partialLength g) 4 volume ≤ ENNReal.ofReal (metricCost C * ε) := by
  obtain ⟨_,_,hh⟩ := PrefixTilt.metric_data H.toNormalizedPrefix
  have he : partialLength g ∘ Local.iso (F.orthogonal w) =
      partialLength (rotate (F.Q w) g) :=
    funext fun x => (HorizontalGraph.rotated (F.orthogonal w) H.prepared.metric x).symm
  rw [← eLpNorm_comp_measurePreserving
    (PrefixTilt.partial_continuous H.prepared.metric).aestronglyMeasurable
    (Local.iso (F.orthogonal w)).measurePreserving,he,ENNReal.ofReal_mul (metricCost_nonneg _)]
  exact le_self_add.trans (le_self_add.trans hh)

theorem second :
    eLpNorm (partialLength g) 2 volume + eLpNorm (secondPartialLength g) 2 volume ≤
      ENNReal.ofReal (√2 * C * ε) :=
  NormalizedPrefix.ordered_bound H.prepared.metric (zero_le_one.trans H.prepared.constant)
    H.prepared.positive_size.le H.prepared.ordered

theorem symbols_lp {p : ℝ≥0∞} {A : ℝ}
    (hp : eLpNorm (partialLength g) p volume ≤ ENNReal.ofReal A) :
    eLpNorm (Low.symbols g) p volume ≤ ENNReal.ofReal (54 * A) := by
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 54)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := partialLength g) ?_ p).trans
    (mul_le_mul_right hp _)
  filter_upwards with x
  rw [Real.norm_of_nonneg (show 0 ≤ partialLength g x from Real.sqrt_nonneg _)]
  exact HorizontalGraph.length_le H.prepared x

theorem first_squared :
    eLpNorm (fun x => partialLength g x ^ 2) 2 volume ≤
      ENNReal.ofReal (metricCost C ^ 2 * ε) := by
  have hm := metricCost_nonneg C
  have he := H.prepared.positive_size.le
  have h : eLpNorm (fun x => partialLength g x ^ 2) 2 volume =
      eLpNorm (partialLength g) 4 volume ^ 2 := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
      show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (μ := volume) (p := 2) (partialLength g) (by norm_num : (0:ℝ) < 2)
  rw [h]
  refine (pow_le_pow_left₀ zero_le (fourth H) 2).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity),mul_pow]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_left he H.prepared.unit_size) (by positivity))

def derivativeCost (C : ℝ) := 1458 * metricCost C ^ 2 + 81 * (√2 * C)

theorem derivative_two :
    eLpNorm (classicalGradient (Low.symbols g)) 2 volume ≤
      ENNReal.ofReal (derivativeCost C * ε) := by
  have hu := ((PrefixTilt.partial_continuous H.prepared.metric).pow 2).aestronglyMeasurable
    (μ := volume)
  have hv := (TrialCurvature.second_continuous H.prepared.metric).aestronglyMeasurable
    (μ := volume)
  have hh := eLpNorm_add_le (hu.const_smul (1458:ℝ)) (hv.const_smul (81:ℝ))
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 1458),
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 81)] at hh
  refine le_trans (eLpNorm_mono_ae ?_) (hh.trans ((add_le_add
    (mul_le_mul_right (first_squared H) _)
    (mul_le_mul_right (le_add_self.trans (second H)) _)).trans_eq ?_))
  · filter_upwards with x
    refine (derivative H.prepared x).trans (le_trans ?_ (le_abs_self _))
    change _ ≤ 1458 * partialLength g x ^ 2 + 81 * secondPartialLength g x
    exact le_of_eq (by ring)
  · have hc := zero_le_one.trans H.prepared.constant
    have he := H.prepared.positive_size.le
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1458),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 81),
      ← ENNReal.ofReal_add (by positivity) (by positivity),derivativeCost]
    congr 1
    ring

def globalCost (C : ℝ) := 54 * (√2 * C) + derivativeCost C + 54 * metricCost C

omit H in
private theorem sqrt_le (a b : ℝ≥0∞) :
    (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) ≤ a + b := by
  have hh : a^2 + b^2 ≤ (a+b)^2 := by
    rw [add_sq]
    exact add_le_add le_self_add le_rfl
  refine (ENNReal.rpow_le_rpow hh (by positivity)).trans_eq ?_
  rw [one_div,← ENNReal.rpow_two,ENNReal.rpow_rpow_inv two_ne_zero]

theorem ambient :
    Low.symbolH1 g + eLpNorm (Low.symbols g) 4 volume ≤ ENNReal.ofReal (globalCost C * ε) := by
  refine (add_le_add ((sqrt_le _ _).trans (add_le_add
    (symbols_lp H (le_self_add.trans (second H))) (derivative_two H)))
    (symbols_lp H (fourth H))).trans_eq ?_
  have hc := zero_le_one.trans H.prepared.constant
  have he := H.prepared.positive_size.le
  have hm := metricCost_nonneg C
  have hd : 0 ≤ derivativeCost C := by unfold derivativeCost; positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),globalCost]
  congr 1
  ring

end Curvature.Initial.LowConnection
