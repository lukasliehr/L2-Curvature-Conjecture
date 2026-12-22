import Curvature.Initial.PrefixTilt.Algebra

/-!
# Uniform errors in the graph and original frame

For `st:PI-regx:forced-strip:tilt`, convert only the finite
quantity T and the uniform constants to real numbers. These
pointwise estimates also give the bulk essential suprema.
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

open Parabolic.Graph (slope metric)
open SpatialBounds (componentError componentSup metricSup direction)

def axisCost (C : ℝ) : ℝ := 24 * (3 * |C| + (tiltK C).toReal)

theorem axisCost_nonneg (C : ℝ) : 0 ≤ axisCost C := by unfold axisCost; positivity

structure Pointwise (Q : Mat 3) (g : Field) (f : Label → ℝ) (w : Label) (K : ℝ) : Prop where
  normal : normalError (rotate Q g) f w ≤ K
  slope : ‖Parabolic.Graph.slope f w‖ ≤ K
  metric : ‖Parabolic.Graph.metric (rotate Q g) f w - 1‖ ≤ K
  component : ∀ i, |componentError Q g f i w| ≤ K

variable (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "t₀" => H.prefix.cap
local notation "τ" => T b H.prefix.cap ε (rotate Q g) u.solution.f u.solution.dt
include H

theorem size_finite : τ < ⊤ := by
  obtain ⟨_,_,_,h,he⟩ := extension H
  exact finite h H.measures H.prefix he ε

theorem pointwise (hw : w ∈ box b) : Pointwise Q g f' w (axisCost C * (τ).toReal) := by
  let x := Φ f' w
  let v := Parabolic.Graph.normal g' f' w
  let e := axis (2 : Fin 3)
  let r := ‖v-e‖
  let D := 3*C*ε
  have hc := zero_le_one.trans H.prepared.constant
  have hr : r ≤ (tiltK C).toReal * (τ).toReal := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (tiltK_finite C).ne (size_finite H).ne)
      (point_tilt H hw)
    rw [ENNReal.toReal_mul,← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    exact hh
  have hD : D ≤ 3 * |C| * (τ).toReal := by
    rw [abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left
      ((ENNReal.ofReal_le_iff_le_toReal (size_finite H).ne).mp (eps_le ..)) (by positivity)
  have he : 24 * (D + r) ≤ axisCost C * (τ).toReal := by
    rw [axisCost,mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hD hr) (by norm_num)
  have ht := H.chart.orthogonal
  have hg : ‖euclideanOperator (g' x - 1)‖ ≤ D := by
    rw [Continuity.Rotation.conjugate_diff ht,Continuity.Rotation.op_norm ht]
    exact H.prepared.op_bound _
  have hn : ‖v‖ ≤ 2 := by
    refine (norm_le H.measures x v).trans_eq ?_
    rw [Continuity.length,show form (g' x) v v = 1 from
      Parabolic.Graph.form_N_self (H.measures.definite x) _,Real.sqrt_one,mul_one]
  have hp := H.slope w hw
  have hs : ‖slope f' w‖ ≤ 2 * (2*r + 4*D) :=
    slope_bound hg (H.measures.definite x) hn hp
  have hγ : ‖metric g' f' w - 1‖ ≤ 2 * (‖slope f' w‖ + 4*D) := gamma_bound hg hp
  have hd : 0 ≤ D := (norm_nonneg _).trans hg
  have hz : 0 ≤ r := norm_nonneg _
  refine ⟨?_,by linarith only [hs,he,hd,hz],by linarith only [hs,hγ,he,hd,hz],?_⟩
  · exact (length_le H.measures x (v-e)).trans (by change 2*r ≤ _; linarith only [he,hd,hz])
  intro i
  have ha := original_error H.prepared (euclideanOperator Q x) (euclideanOperator Q v)
    (direction Q) i ((Local.norm_map ht v).trans_le hn)
  rw [direction,← map_sub,Local.norm_map ht] at ha
  change |componentError Q g f' i w| ≤ 6 * D + r at ha
  linarith only [ha,he,hd,hz]

theorem pointwise_ext {r : ℝ} (hr : r ≤ axisCost C * (τ).toReal) :
    ENNReal.ofReal r ≤ ENNReal.ofReal (axisCost C) * τ := by
  rw [← ENNReal.ofReal_toReal (size_finite H).ne,← ENNReal.ofReal_mul (axisCost_nonneg C)]
  exact ENNReal.ofReal_le_ofReal hr

theorem pointwise_bulk {F : Label → ℝ} (hf : ∀ w ∈ box b, ‖F w‖ ≤ axisCost C * (τ).toReal) :
    bulk b g' f' ⊤ F ≤ ENNReal.ofReal (axisCost C) * τ := by
  rw [bulk,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem H.prefix.closed_region.measurableSet] with x hx
  obtain ⟨w,hw,rfl⟩ := hx
  rw [Function.comp_apply,H.prefix.inverse hw,← ofReal_norm]
  exact pointwise_ext H (hf w hw)

theorem component_bound :
    componentSup Q g f' b ≤ ENNReal.ofReal (axisCost C) * τ := by
  refine iSup_le fun i => pointwise_bulk H ?_
  exact fun _ hw => (pointwise H hw).component i

theorem normal_bound :
    bulk b g' f' ⊤ (normalError g' f') ≤ ENNReal.ofReal (axisCost C) * τ := by
  refine pointwise_bulk H fun w hw => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ normalError g' f' w from Real.sqrt_nonneg _)]
  exact (pointwise H hw).normal

theorem metric_bound : metricSup g' f' b ≤ ENNReal.ofReal (axisCost C) * τ := by
  refine iSup₂_le fun w hw => ?_
  rw [← ofReal_norm]
  exact pointwise_ext H (pointwise H hw).metric

theorem horizontal_bound : slopeSup b f' ≤ ENNReal.ofReal (axisCost C) * τ := by
  refine iSup₂_le fun w hw => ?_
  rw [← ofReal_norm]
  exact pointwise_ext H (pointwise H hw).slope

end Curvature.Initial.PrefixTilt
