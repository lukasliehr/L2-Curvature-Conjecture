import Curvature.Initial.IncomingCoefficients.Point
import Curvature.Initial.PrefixTilt.Connection

/-!
# Fourth space-time norm of the graph connection

For `st:fd067-2:incoming` use the available bulk fourth norm
of the second fundamental form. The other summand is controlled
by the Cartesian first derivatives of the metric on full space.
Both are integrated on the graph product with ds dy.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingCoefficients
open Parabolic.Graph (Field Ambient Plane Label Φ metric normal horizontal)
open RicciCoordinates (Mat form grad)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (induced thetaSize Bγ gammaChange gammaConnection planeSup)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open SpatialBounds (partialLength)
open FirstOrder.Metric (metricCost metricCost_nonneg)
variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

local notation "g'" => rotate Q g
local notation "k'" => rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt

local notation "μB" => volume.restrict (box b)

theorem connection_le (g : Field) (f : Label → ℝ) (w : Label) :
    ‖gammaConnection g f w‖ ≤ ‖Bγ g f w‖ := by
  rw [Bγ,Real.norm_of_nonneg (show 0 ≤ gammaConnection g f w from Real.sqrt_nonneg _)]
  exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_abs_self _)

theorem change_abs (h : GraphMeasures.Data b g f dt) {w : Label} (hw : w ∈ box b) :
    ‖change g f w‖ ≤ 16 * ‖Bγ g f w‖ := by
  rw [Real.norm_of_nonneg (show 0 ≤ change g f w from Real.sqrt_nonneg _)]
  exact (change_le h hw).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (show 0 ≤ gammaConnection g f w from Real.sqrt_nonneg _)).trans
      (le_abs_self _)) (by norm_num))

theorem estimates_four (h : GraphMeasures.Data b g f dt) :
    eLpNorm (change g f) 4 μB + eLpNorm (gammaConnection g f) 4 μB ≤ 17 * eLpNorm (Bγ g f) 4 μB := by
  have ha := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := change g f) (g := Bγ g f)
    (μ := μB) ((ae_restrict_mem (GraphMeasures.measurable_box b)).mono
      (fun _ hw => change_abs h hw)) 4
  rw [ENNReal.ofReal_ofNat] at ha
  exact (add_le_add ha (eLpNorm_mono (connection_le g f))).trans_eq (by ring)

theorem estimates_slices (h : GraphMeasures.Data b g f dt) :
    slices b g f ≤ 17 * planeSup b 4 (Bγ g f) := by
  refine iSup₂_le fun s hs => ?_
  have ha := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun y => change g f (s,y)) (g := fun y => Bγ g f (s,y)) (μ := volume)
    (.of_forall fun y => change_abs h (w := (s,y)) ⟨hs,trivial⟩) 4
  rw [ENNReal.ofReal_ofNat] at ha
  refine (add_le_add ha (eLpNorm_mono (fun y => connection_le g f (s,y)))).trans ?_
  have ht : fourth (Bγ g f) s ≤ planeSup b 4 (Bγ g f) := le_iSup₂_of_le s hs le_rfl
  exact (add_le_add (mul_le_mul_right ht 16) ht).trans_eq (by ring)

variable (H : NormalizedPrefix C ε g k Q u b)
local notation "θ" => thetaSize H.prefix.cap g' f' dt'

include H in
theorem fourth_bound :
    eLpNorm (Bγ g' f') 4 μB ≤ ENNReal.ofReal (PrefixTilt.connectionCost C) *
      (bulk b g' f' 4 θ + ENNReal.ofReal ε) := by
  obtain ⟨c,_,_,h,_⟩ := PrefixTilt.extension H
  have hd := PrefixTilt.theta_decay h H.prefix
  have ht := hd.choose_spec.cont
  have hg := PrefixTilt.partial_continuous H.measures.metric
  have hG := hg.comp_continuousOn H.measures.smooth_graph.continuousOn
  have hi := PrefixTilt.product_lower h H.measures H.prefix (by norm_num : (1:ℝ≥0∞) ≤ 4) hd
  obtain ⟨_,_,hh⟩ := PrefixTilt.metric_data H
  have hu : eLpNorm (partialLength g' ∘ Φ f') 4 μB ≤
      64 * ENNReal.ofReal (metricCost C) * ENNReal.ofReal ε := by
    rw [mul_assoc]
    exact (FirstOrder.product_full H.measures hg (by norm_num)).trans
      (mul_le_mul_right (le_self_add.trans (le_self_add.trans hh)) _)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun w => θ w + partialLength g' (Φ f' w))
    ((ae_restrict_mem (GraphMeasures.measurable_box b)).mono (PrefixTilt.connection_abs H)) 4).trans ?_
  refine (mul_le_mul_right ((eLpNorm_add_le (ht.aestronglyMeasurable (GraphMeasures.measurable_box b))
    (hG.aestronglyMeasurable (GraphMeasures.measurable_box b)) (by norm_num)).trans
      (add_le_add hi hu)) _).trans ?_
  have hm := metricCost_nonneg C
  rw [PrefixTilt.connectionCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 450000),
    ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,mul_assoc (450000:ℝ≥0∞),mul_add _ (bulk ..)]
  exact mul_le_mul_right (add_le_add (mul_le_mul_left le_self_add _)
    (mul_le_mul_left le_add_self _)) _

end Curvature.Initial.IncomingCoefficients
