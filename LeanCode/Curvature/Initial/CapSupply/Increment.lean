import Curvature.Initial.CapSupply.Symbol
import Curvature.Initial.VerticalTrace.Area
import Curvature.Initial.ScalarRows.Kernel

/-!
# Recovering the angular width in the trace term

For `st:initial-dd:near-supply:cap` (2), the remainder vanishes
off the fixed ball. Its angular increment therefore has leaf norm
bounded by the cap radius times a uniform ball-area factor.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapSupply
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport band cap width extended)
open Bounds (D Bounded)
open Inversion (Seed Amplitude)
open Differentiate (unit normalization)
open Optical.NormalData (plus)
open PacketInput (Parameters Input)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


def incrementCost (c : ℝ) := π/2 * c * √(√5 * π * (3/2)^2)

theorem incrementCost_nonneg {c : ℝ} (hc : 1 ≤ c) : 0 ≤ incrementCost c := by
  have := zero_lt_one.trans_le hc
  unfold incrementCost
  positivity

variable {P : Parameters} {ε B c Λ : ℝ} (I : Input P ε)
    (hB : 2 ≤ B) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hh : c * (width hΛ).val ≤ 1/4)
    {ν : Sphere} {f : D} (hf : f ∈ band Λ B)
    (hs : AngleSupport f (cap ν (c * (width hΛ).val)))


variable {b₀ : Sphere → ℂ} {r : Amplitude} {V : ℝ} (H : Symbol b₀ r V)
include H hc

theorem error_trace (ν : Sphere) :
    I.phase.leafSup plus (error ν r) (cap ν (c * (width hΛ).val)) ≤
      ENNReal.ofReal (incrementCost c * (width hΛ).val * V) := by
  rw [leaf_eq]
  refine iSup_le fun w => iSup_le fun hw => iSup_le fun s => ?_
  rw [I.same_area]
  let K := {x : (I.graph.phase w).level s | x.val ∈ closedBall (0:Space) (3/2)}
  have hm : MeasurableSet K := measurableSet_closedBall.preimage measurable_subtype_coe
  let C := (π/2) * (c * (width hΛ).val) * V
  have hh' := (width hΛ).property.1
  have hv := H.nonneg
  have hc' := zero_lt_one.trans_le hc
  have hC : 0 ≤ C := by unfold C; positivity
  have ha : I.graph.area w s K ≤ ENNReal.ofReal (√5 * π * (3/2)^2) :=
    I.graph.closed_ball w s (by norm_num)
  calc
    _ ≤ eLpNorm (K.indicator fun _ => C) 2 (I.graph.area w s) := by
      apply eLpNorm_mono
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx,Real.norm_of_nonneg hC]
        exact H.error_le hw
      have he : 3/2 < ‖x.val‖ := lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))
      rw [H.error_zero he,norm_zero]
      exact norm_nonneg _
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (√5 * π * (3/2)^2) ^ (1/2:ℝ) := by
      rw [eLpNorm_indicator_const hm (by norm_num) (by norm_num),← ofReal_norm,
        Real.norm_of_nonneg hC,ENNReal.toReal_ofNat]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow ha (by norm_num)) _
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul hC,← Real.sqrt_eq_rpow]
      congr 1
      unfold C incrementCost
      ring

include hh hf hs in
theorem error_bound :
    eLpNorm (I.phase.T plus (H.error_bounded ν) f) 2 I.geometry.volumeG ≤
      ENNReal.ofReal (coCost B c * incrementCost c * V) * ‖f.val‖ₑ := by
  have he := error_trace I hc hΛ H ν
  have hcost : 0 < coCost B c := zero_lt_one.trans_le (coCost_one B c)
  have hL := zero_lt_one.trans_le hΛ
  have hp := (width hΛ).property.1
  refine (trace_bound I hc hΛ hh hf hs (H.error_bounded ν)
    (he.trans_lt ENNReal.ofReal_lt_top)).trans ?_
  apply mul_le_mul_left _ _
  refine (mul_le_mul_right he _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have he' : Λ * (width hΛ).val ^ 2 = 1 := by
    rw [ScalarAssembly.Kernel.width_sq hΛ,mul_inv_cancel₀ hL.ne']
  congr 1
  linear_combination coCost B c * incrementCost c * V * he'

end Curvature.Initial.CapSupply
