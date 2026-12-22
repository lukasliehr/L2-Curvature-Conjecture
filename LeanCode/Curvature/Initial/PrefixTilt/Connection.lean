import Curvature.Initial.PrefixTilt.Decay
import Curvature.Initial.FirstOrder.Metric
import Curvature.Initial.ConnectionTrace

/-!
# Connection bounds through both caps

For `st:PI-regx:forced-strip:tilt`, use the metric derivative
as a Cartesian array, including its half-order trace to obtain
the plane L² norm. The graph connection estimate is pointwise
and therefore controls each closed slice separately.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixTilt
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box bulk leafSup Prefix)
open SpatialBounds (thetaSize Bγ partialLength planeSup)
open GraphExtension (plus)
open Propagation (Vanishes)
open FirstOrder.Metric (metricCost metricCost_nonneg G G_norm G_smooth)
open RicciCoordinates (Mat)
open Local (rotate)

variable {C ε b c : ℝ} {g k : Field} {f dt : Label → ℝ} {F : Label → ℝ} {p : ℝ≥0∞}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

theorem product_lower (h : GraphExtension.Chart g k b c (plus f))
    (m : GraphMeasures.Data b g f dt) (P : Prefix b f dt) (hp : 1 ≤ p) (hF : Vanishes b F) :
    eLpNorm F p (volume.restrict (box b)) ≤ 8 * bulk b g f p F := by
  obtain ⟨_,hA⟩ := hF
  rw [Propagation.Norms.transfer P h.prepared hA]
  refine (eLpNorm_le_of_measure_le_smul (FirstOrder.chart_compare m).1).trans
    (mul_le_mul_left ?_ _)
  have he : (1 / p).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one,one_div]; exact ENNReal.inv_le_one.mpr hp)
  exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 8) he).trans_eq
    (ENNReal.rpow_one _)

theorem partial_continuous (hg : ContDiff ℝ ∞ g) : Continuous (partialLength g) := by
  rw [← funext (G_norm g)]
  exact (G_smooth hg).continuous.norm

def connectionCost (C : ℝ) := 450000 * (8 + 64 * metricCost C)

theorem base_le (C : ℝ) : 450000 ≤ connectionCost C := by
  unfold connectionCost
  linarith [metricCost_nonneg C]

private theorem budget {X Y E : ℝ≥0∞}
    (hX : X ≤ 8 * Y) {U : ℝ≥0∞} (hU : U ≤ 64 * ENNReal.ofReal (metricCost C) * E) :
    ENNReal.ofReal 450000 * (X + U) ≤ ENNReal.ofReal (connectionCost C) * (Y + E) := by
  have hm := metricCost_nonneg C
  rw [connectionCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 450000),
    ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,mul_assoc,mul_add _ Y]
  exact mul_le_mul_right (add_le_add (hX.trans (mul_le_mul_left le_self_add _))
    (hU.trans (mul_le_mul_left le_add_self _))) _

variable (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "θ" => thetaSize H.prefix.cap (rotate Q g) u.solution.f u.solution.dt

include H

theorem metric_data :
    ∃ z : FirstOrder.Metric.Path b, FirstOrder.Metric.Represents g' f' z ∧
      eLpNorm (partialLength g') 4 volume + eLpNorm (partialLength g') 6 volume +
        FirstOrder.Metric.traceSize g' f' z ≤ ENNReal.ofReal (metricCost C) * ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_mul (metricCost_nonneg C)]
  exact FirstOrder.Metric.estimate H.measures H.compact H.prepared.constant
    H.prepared.positive_size.le H.prepared.unit_size H.derivative_bound

theorem metric_trace (hp : p = 2 ∨ p = 4) {s : ℝ} (hs : s ∈ times b) :
    eLpNorm (fun y => partialLength g' (Φ f' (s,y))) p volume ≤
      ENNReal.ofReal (metricCost C) * ENNReal.ofReal ε := by
  obtain ⟨z,hz,hh⟩ := metric_data H
  let t : times b := ⟨s,hs⟩
  have he : ‖z t‖ₑ + eLpNorm (fun y => G g' (Φ f' (s,y))) 4 volume ≤
      ENNReal.ofReal (metricCost C) * ENNReal.ofReal ε :=
    (le_iSup (fun τ : times b => ‖z τ‖ₑ +
      eLpNorm (fun y => G g' (Φ f' (τ,y))) 4 volume) t).trans (le_add_self.trans hh)
  have hv : (fun y => partialLength g' (Φ f' (s,y))) = fun y => ‖G g' (Φ f' (s,y))‖ :=
    funext fun _ => (G_norm _ _).symm
  rw [hv,eLpNorm_norm]
  rcases hp with rfl|rfl
  · exact (FirstOrder.leaf_norms (hz t)).1.trans (le_self_add.trans he)
  exact le_add_self.trans he

theorem connection (w : Label) (hw : w ∈ box b) :
    Bγ g' f' w ≤ 450000 * (θ w + partialLength g' (Φ f' w)) :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (ConnectionTrace.on_prefix H.prefix
    (Local.of_radius H.rotated.local_data.toData) hw (H.measures.bounds _) (H.slope w hw))

theorem connection_abs (w : Label) (hw : w ∈ box b) :
    ‖Bγ g' f' w‖ ≤ 450000 * ‖θ w + partialLength g' (Φ f' w)‖ := by
  have hh : 0 ≤ Bγ g' f' w := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hh]
  exact (connection H w hw).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

theorem connection_leaves (hp : p = 2 ∨ p = 4) :
    planeSup b p (Bγ g' f') ≤ ENNReal.ofReal (connectionCost C) *
      (leafSup b g' f' p θ + ENNReal.ofReal ε) := by
  obtain ⟨c,_,_,h,_⟩ := extension H
  obtain ⟨_,ht⟩ := theta_decay h H.prefix
  have hp' : 1 ≤ p := by rcases hp with rfl|rfl <;> norm_num
  have hg := (partial_continuous H.measures.metric).comp_continuousOn H.measures.smooth_graph.continuousOn
  refine iSup₂_le fun s hs => ?_
  have hθ : Continuous (fun y => θ (s,y)) := Parabolic.Graph.slice_continuous ht.cont hs
  have hG : Continuous (fun y => partialLength g' (Φ f' (s,y))) :=
    Parabolic.Graph.slice_continuous hg hs
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun y => θ (s,y) + partialLength g' (Φ f' (s,y)))
    (.of_forall fun y => connection_abs H (s,y) ⟨hs,trivial⟩) p).trans ?_
  refine (mul_le_mul_right (eLpNorm_add_le hθ.aestronglyMeasurable hG.aestronglyMeasurable hp') _).trans
    (budget ?_ ?_)
  · refine (FirstOrder.leaf_lower H.measures hs hp' _).trans
      (mul_le_mul_right ?_ _)
    exact le_iSup₂_of_le s hs le_rfl
  rw [mul_assoc]
  exact (metric_trace H hp hs).trans (le_mul_of_one_le_left zero_le (by norm_num))

theorem connection_six :
    eLpNorm (Bγ g' f') 6 (volume.restrict (box b)) ≤ ENNReal.ofReal (connectionCost C) *
      (bulk b g' f' 6 θ + ENNReal.ofReal ε) := by
  obtain ⟨c,_,_,h,_⟩ := extension H
  have hd := theta_decay h H.prefix
  have ht := hd.choose_spec.cont
  have hg := partial_continuous H.measures.metric
  have hG := hg.comp_continuousOn H.measures.smooth_graph.continuousOn
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun w => θ w + partialLength g' (Φ f' w))
    ((ae_restrict_mem (GraphMeasures.measurable_box b)).mono (connection_abs H)) 6).trans ?_
  refine (mul_le_mul_right (eLpNorm_add_le (ht.aestronglyMeasurable (GraphMeasures.measurable_box b))
    (hG.aestronglyMeasurable (GraphMeasures.measurable_box b)) (by norm_num)) _).trans
    (budget (product_lower h H.measures H.prefix (by norm_num) hd) ?_)
  obtain ⟨_,_,hh⟩ := metric_data H
  rw [mul_assoc]
  exact (FirstOrder.product_full H.measures hg (by norm_num)).trans
    (mul_le_mul_right (le_add_self.trans (le_self_add.trans hh)) _)

end Curvature.Initial.PrefixTilt
