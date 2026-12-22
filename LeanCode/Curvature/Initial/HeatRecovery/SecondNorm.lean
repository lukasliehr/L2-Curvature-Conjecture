import Curvature.Initial.HeatRecovery.Second
import Curvature.Initial.LapseRecovery

/-!
# L² norm of the tangential Hessian

For `st:fd067-2:heat-q`, sum the four ordered partials and
use Hölder on the connection correction. Its two fourth norms
cost d²ε and dε. The common size L includes their product.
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

open StripParabolic (space)
open FirstOrder.Metric (metricCost metricCost_nonneg)

def changeCost (C : ℝ) := 8 * IncomingAll.constant C + 64 * metricCost C
def correctionCost (C : ℝ) := 8 * IncomingAll.constant C * changeCost C
def secondCost (C : ℝ) := 8 * 48 * (4 * heatCost C + 900000 * correctionCost C)

theorem changeCost_nonneg (C : ℝ) : 0 ≤ changeCost C := by
  have hh := zero_lt_one.trans_le (factor_one C)
  have hc := metricCost_nonneg C
  unfold changeCost
  positivity

theorem correctionCost_nonneg (C : ℝ) : 0 ≤ correctionCost C := by
  have hh := zero_lt_one.trans_le (factor_one C)
  have hc := changeCost_nonneg C
  unfold correctionCost
  positivity

theorem secondCost_pos (hc : 1 ≤ C) : 0 < secondCost C := by
  have hh := heatCost_pos hc
  have hk := correctionCost_nonneg C
  unfold secondCost
  positivity

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H
local notation "θ" => thetaSize c' g' f' dt'
local notation "da" => gradLength c' g' f' dt'
local notation "v'" => vLength c' g' f' dt'
local notation "p'" => deviation g' f' dt'
local notation "K" => IncomingAll.constant C
local notation "μB" => volume.restrict (box b)

local notation "D₂" => D2aLength c' g' f' dt'
local notation "U" => majorant c' g' f' dt'
local notation "G" => change c' g' f' dt'

theorem change_continuous : ContinuousOn G (box b) :=
  (theta_continuous H).add ((PrefixTilt.partial_continuous
    H.measures.metric).comp_continuousOn H.measures.smooth_graph.continuousOn)

theorem ordered_continuous (i j : Fin 2) :
    ContinuousOn (space i (space j p')) (box b) :=
  (StripParabolic.space_data (StripParabolic.space_data (lapse_data H) j) i).smooth.continuousOn

theorem array_continuous : ContinuousOn (array p') (box b) :=
  continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (ordered_continuous H i j).abs

variable (hs : d^2 * ε ≤ StripParabolic.smallness C)
include hs

theorem array_bound :
    eLpNorm (array p') 2 μB ≤ ENNReal.ofReal (4 * heatCost C * L d ε) := by
  let V (i j : Fin 2) := fun w => |space i (space j p') w|
  have hm := GraphMeasures.measurable_box b
  let M := ENNReal.ofReal (heatCost C * L d ε)
  have hv (i j) : eLpNorm (V i j) 2 μB ≤ M := by
    simpa only [Real.norm_eq_abs] using ((eLpNorm_norm (μ := μB) (p := 2)
      (space i (space j p'))).trans_le (ordered_bound H hs i j))
  have hc (i j) : AEStronglyMeasurable (V i j) μB :=
    (ordered_continuous H i j).abs.aestronglyMeasurable hm
  have hi (i) : eLpNorm (V i 0 + V i 1) 2 μB ≤ M + M :=
    (eLpNorm_add_le (hc i 0) (hc i 1) (by norm_num)).trans (add_le_add (hv i 0) (hv i 1))
  have he : array p' = (V 0 0 + V 0 1) + (V 1 0 + V 1 1) := by
    funext w
    simp only [array,Fin.sum_univ_two,Pi.add_apply,V]
  rw [he,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  refine (eLpNorm_add_le ((hc 0 0).add (hc 0 1)) ((hc 1 0).add (hc 1 1))
    (by norm_num)).trans ((add_le_add (hi 0) (hi 1)).trans_eq ?_)
  change M+M+(M+M) = 4*M
  ring

theorem change_four : eLpNorm G 4 μB ≤ ENNReal.ofReal (changeCost C * (d^2 * ε)) := by
  have hc := PrefixTilt.partial_continuous H.measures.metric
  have hv := hc.comp_continuousOn H.measures.smooth_graph.continuousOn
  have hm := GraphMeasures.measurable_box b
  obtain ⟨_,_,hh⟩ := PrefixTilt.metric_data H.toNormalizedPrefix
  have he : ε ≤ d^2 * ε := le_mul_of_one_le_left H.positive.le
    (one_le_pow₀ (one_le_two.trans H.size))
  have ht := zero_lt_one.trans_le (factor_one C)
  have hg := metricCost_nonneg C
  rw [changeCost,add_mul,ENNReal.ofReal_add (by have := H.positive; positivity)
    (by have := H.positive; positivity)]
  refine (eLpNorm_add_le ((theta_continuous H).aestronglyMeasurable hm)
    (hv.aestronglyMeasurable hm) (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans (add_le_add
      (theta_four H (hs.trans (StripParabolic.smallness_mem C).2)) ?_)
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul hg]
  exact (FirstOrder.product_full H.measures hc (by norm_num)).trans (mul_le_mul_right
    ((le_self_add.trans (le_self_add.trans hh)).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal he) _)) _)

theorem correction_bound :
    eLpNorm (da * G) 2 μB ≤ ENNReal.ofReal (correctionCost C * L d ε) := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hm := GraphMeasures.measurable_box b
  have hk := zero_lt_one.trans_le (factor_one C)
  have hd := one_le_two.trans H.size
  have hd' := zero_lt_one.trans_le hd
  have he := H.positive
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
    ((change_continuous H).aestronglyMeasurable hm)
    ((da_continuous H).aestronglyMeasurable hm)).trans
      ((mul_le_mul' (da_four H (hs.trans (StripParabolic.smallness_mem C).2))
        (change_four H hs)).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (higher (n := 3) (by decide) hd he.le) (correctionCost_nonneg C))
  unfold correctionCost
  ring

theorem d2a_product : eLpNorm D₂ 2 μB ≤
    ENNReal.ofReal (48 * ((4 * heatCost C + 900000 * correctionCost C) * L d ε)) := by
  have hh : ∀ᵐ w ∂μB, ‖D₂ w‖ ≤ 48 * ‖U w‖ := by
    filter_upwards [ae_restrict_mem (GraphMeasures.measurable_box b)] with w hw
    rw [Real.norm_of_nonneg (show 0 ≤ D₂ w from Real.sqrt_nonneg _)]
    exact (d2a_pointwise H hw).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 48)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 2).trans (mul_le_mul_right ?_ _)
  have hm := GraphMeasures.measurable_box b
  have hc := ((da_continuous H).mul (change_continuous H)).aestronglyMeasurable (μ := volume) hm
  have hv := heatCost_pos H.constant
  have hL := L_nonneg d H.positive.le
  have hG := correctionCost_nonneg C
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (eLpNorm_add_le ((array_continuous H).aestronglyMeasurable hm)
    (hc.const_smul (900000:ℝ)) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add
      (array_bound H hs) ?_)
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 900000),
    mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 900000)]
  exact mul_le_mul_right (correction_bound H hs) _

theorem d2a_bound :
    bulk b g' f' 2 D₂ ≤ ENNReal.ofReal (secondCost C * L d ε) := by
  have hv := (LapseRecovery.Dv_continuous (LapseBridge.chart H) H.prefix
    (NormalLapseEstimate.speed_eq H)).2
  have hh := hv.comp H.prefix.continuous_inverse (fun _ hx => Parabolic.Graph.labels_mem hx)
  have hu := FirstOrder.product_upper H.measures hh (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have he : (D₂ ∘ Parabolic.Graph.labels (times b) f') ∘ Φ f' =ᵐ[FirstOrder.product b] D₂ := by
    filter_upwards [ae_restrict_mem (GraphMeasures.measurable_box b)] with w hw
    rw [Function.comp_apply,Function.comp_apply,H.prefix.inverse hw]
  rw [eLpNorm_congr_ae he] at hu
  rw [secondCost,mul_assoc,mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
    ENNReal.ofReal_ofNat]
  exact hu.trans (mul_le_mul_right (d2a_product H hs) _)

end Curvature.Initial.HeatRecovery
