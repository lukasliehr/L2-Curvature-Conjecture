import Curvature.Initial.NormalLapseEstimate.Estimates
import Curvature.Initial.NormalLapseEstimate.Remainder
import Curvature.Initial.NormalLapseEstimate.Ambient
import Curvature.Initial.Incoming
import Curvature.Initial.LapseRecovery.Continuity

/-!
# Graph fields in the unweighted source estimates

Use a common constant at the larger scale d² ε, retaining the
smaller ε scale for the ambient derivative and Ricci terms.
The coefficient sizes below are on each closed slice.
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


open FirstOrder.Metric (metricCost metricCost_nonneg)

def sizeCost (C : ℝ) := 8 + 8 * |C| + 8 * Incoming.constant C + metricCost C

theorem sizeCost_le (C : ℝ) :
    8 ≤ sizeCost C ∧ 8 * C ≤ sizeCost C ∧ 8 * Incoming.constant C ≤ sizeCost C ∧
      metricCost C ≤ sizeCost C := by
  unfold sizeCost
  have hm := metricCost_nonneg C
  have hi := Incoming.constant_one C
  have hc := le_abs_self C
  have ho := abs_nonneg C
  constructor
  · linarith
  exact ⟨by linarith, by linarith,by linarith⟩

theorem sizeCost_nonneg (C : ℝ) : 0 ≤ sizeCost C := (by norm_num : (0:ℝ) ≤ 8).trans
  (sizeCost_le C).1

open FirstOrder (product)
open LapseBridge (chart)
open SpatialBounds (DvLength)
variable {C CD ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "k'" => rotate Q k₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

local notation "θ" => thetaSize c' g' f' dt'
local notation "V" => vLength c' g' f' dt'
local notation "κ" => tensorLength g' k' ∘ Φ f'
local notation "δ" => gradLength c' g' f' dt'
local notation "∂V" => DvLength c' g' f' dt'
local notation "∂q" => DqLength c' g' f' dt'
local notation "∂θ" => thetaLength c' g' f' dt'
local notation "R" => R₀ g' k' f'
local notation "ω" => W c' g' f' dt'
local notation "η" => d^2 * ε
local notation "P" => sizeCost C

include H

theorem one_d : 1 ≤ d := one_le_two.trans H.size

theorem eps_eta : ε ≤ η :=
  le_mul_of_one_le_left H.positive.le (one_le_pow₀ (one_d H))

theorem d_eta : d * ε ≤ η :=
  mul_le_mul_of_nonneg_right (by nlinarith [one_d H]) H.positive.le

theorem eta_nonneg : 0 ≤ η := H.positive.le.trans (eps_eta H)

theorem ambient_two : Two b R (P * ε) := by
  have hm := sizeCost_nonneg C
  refine ⟨(R₀_continuous H.toNormalizedPrefix).aestronglyMeasurable
    (GraphMeasures.measurable_box b),mul_nonneg hm H.positive.le,?_⟩
  exact (R₀_two H.toNormalizedPrefix).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (sizeCost_le C).2.1 H.positive.le))

theorem graph_estimate {v : Label → ℝ} {p : ℝ≥0∞} {A : ℝ} (hp : 1 ≤ p)
    (hv : ContinuousOn v (box b)) (hn : 0 ≤ A)
    (he : bulk b g' f' p v ≤ ENNReal.ofReal A) :
    Estimate (product b) p v (8*A) := by
  refine ⟨hv.aestronglyMeasurable (GraphMeasures.measurable_box b),
    mul_nonneg (by norm_num) hn,?_⟩
  let V' := v ∘ Parabolic.Graph.labels (times b) f'
  have hc : ContinuousOn V' (region b f') :=
    hv.comp H.prefix.continuous_inverse fun _ hx => Parabolic.Graph.labels_mem hx
  have hh : v =ᵐ[product b] V' ∘ Φ f' := (ae_restrict_mem (GraphMeasures.measurable_box b)).mono
    fun w hw => congrArg v (H.prefix.inverse hw).symm
  rw [eLpNorm_congr_ae hh,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  exact (FirstOrder.product_lower H.measures hc hp).trans (mul_le_mul_right he _)

theorem slice_estimate_four {v : Label → ℝ} {A : ℝ} (hv : ContinuousOn v (box b))
    (hn : 0 ≤ A) (he : leafSup b g' f' 4 v ≤ ENNReal.ofReal A) :
    Four b v (8*A) := by
  intro s hs
  have hc : Continuous (fun y => v (s,y)) :=
    hv.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hs,trivial⟩
  refine ⟨hc.aestronglyMeasurable,mul_nonneg (by norm_num) hn,?_⟩
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  exact (FirstOrder.leaf_lower H.measures hs (by norm_num : (1:ℝ≥0∞) ≤ 4) _).trans
    (mul_le_mul_right ((le_iSup₂_of_le s hs le_rfl).trans he) _)

theorem partial_m4 : Four b (partialLength g' ∘ Φ f') (P * η) := by
  intro s hs
  have hc := (PrefixTilt.partial_continuous (LapseBridge.smoothData H).metric).comp_continuousOn
    H.measures.smooth_graph.continuousOn
  have hh : Continuous (fun y => partialLength g' (Φ f' (s,y))) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hs,trivial⟩
  refine ⟨hh.aestronglyMeasurable,mul_nonneg (sizeCost_nonneg C) (eta_nonneg H),?_⟩
  refine (PrefixTilt.metric_trace H.toNormalizedPrefix (.inr rfl) hs).trans ?_
  rw [← ENNReal.ofReal_mul (metricCost_nonneg C)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (sizeCost_le C).2.2.2 (eps_eta H)
    H.positive.le (sizeCost_nonneg C))

theorem tensor_cont : ContinuousOn κ (box b) :=
  (tensor_continuous (LapseBridge.smoothData H)).comp_continuousOn H.measures.smooth_graph.continuousOn

omit H in
theorem size_scale (C : ℝ) {a t : ℝ} (ha : 0 ≤ a) (he : a ≤ t) :
    8 * (Incoming.constant C * a) ≤ sizeCost C * t := by
  rw [← mul_assoc]
  exact mul_le_mul (sizeCost_le C).2.2.1 he ha (sizeCost_nonneg C)


variable (hsmall : d^2 * ε ≤ 1)
include hsmall

theorem k_m4 : Four b κ (P * η) := fun s hs =>
  (slice_estimate_four H (tensor_cont H) (mul_nonneg (zero_le_one.trans (Incoming.constant_one C))
    H.positive.le) (Incoming.estimates H hsmall).kM4 s hs).enlarge (size_scale C H.positive.le (eps_eta H))

theorem theta_m4 : Four b θ (P * η) := fun s hs =>
  (slice_estimate_four H (LapseRecovery.theta_continuous H.toNormalizedPrefix)
    (mul_nonneg (zero_le_one.trans (Incoming.constant_one C)) (eta_nonneg H))
    (Incoming.estimates H hsmall).thetaM4 s hs).enlarge (size_scale C (eta_nonneg H) le_rfl)

theorem v_m4 : Four b V (P * η) := by
  have h := mul_nonneg (zero_le_one.trans (one_d H)) H.positive.le
  intro s hs
  exact (slice_estimate_four H (LapseRecovery.v_continuous (chart H) H.prefix)
    (mul_nonneg (zero_le_one.trans (Incoming.constant_one C)) h)
    (Incoming.estimates H hsmall).M4v s hs).enlarge (size_scale C h (d_eta H))

theorem W_m4 : Four b ω (3 * P * η) := by
  intro s hs
  exact (((partial_m4 H s hs).add (theta_m4 H hsmall s hs)).add (v_m4 H hsmall s hs)).enlarge
    (by ring_nf; exact le_rfl)

theorem low_m4 : Four b (low c' g' k' f' dt') (3 * P * η) := by
  intro s hs
  exact (((theta_m4 H hsmall s hs).add (v_m4 H hsmall s hs)).add (k_m4 H hsmall s hs)).enlarge
    (by ring_nf; exact le_rfl)

end Curvature.Initial.NormalLapseEstimate
