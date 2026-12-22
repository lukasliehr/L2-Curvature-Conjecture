import Curvature.Initial.TrialCurvature.Volume.Continuity

/-!
# Product measure estimates on the closed slab

Use the graph map to pass between the two measures. Restriction
to the image is performed before composing with the graph map.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box bulk gradLength tensorLength derivativeLength ricciLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open FirstOrder.Metric (metricCost metricCost_nonneg)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


namespace Volume

structure Term (b : ℝ) (p : ℝ≥0∞) (v : Label → ℝ) (A : ℝ) : Prop where
  continuous : ContinuousOn v (box b)
  nonneg : 0 ≤ A
  bound : eLpNorm v p (volume.restrict (box b)) ≤ ENNReal.ofReal A

namespace Term

variable {b A B : ℝ} {p : ℝ≥0∞} {v z : Label → ℝ}

theorem enlarge (h : Term b p v A) (ha : A ≤ B) : Term b p v B :=
  ⟨h.continuous,h.nonneg.trans ha,h.bound.trans (ENNReal.ofReal_le_ofReal ha)⟩

theorem add (h : Term b p v A) (k : Term b p z B) (hp : 1 ≤ p := by norm_num) :
    Term b p (fun y => v y + z y) (A+B) := by
  refine ⟨h.continuous.add k.continuous,add_nonneg h.nonneg k.nonneg,?_⟩
  rw [ENNReal.ofReal_add h.nonneg k.nonneg]
  exact (eLpNorm_add_le (h.continuous.aestronglyMeasurable (GraphMeasures.measurable_box b))
    (k.continuous.aestronglyMeasurable (GraphMeasures.measurable_box b)) hp).trans
      (add_le_add h.bound k.bound)

theorem square (h : Term b 4 v A) : Term b 2 (fun y => v y^2) (A^2) := by
  refine ⟨h.continuous.pow 2,sq_nonneg _,?_⟩
  have he : eLpNorm (fun y => v y^2) 2 (volume.restrict (box b)) =
      eLpNorm v 4 (volume.restrict (box b)) ^ 2 := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,ENNReal.rpow_two,ENNReal.ofReal_ofNat,
      show (2:ℝ≥0∞) * 2 = 4 by norm_num] using
      eLpNorm_norm_rpow (μ := volume.restrict (box b)) (p := 2) v (by norm_num : (0:ℝ) < 2)
  rw [he,ENNReal.ofReal_pow h.nonneg]
  exact pow_le_pow_left₀ zero_le h.bound _

theorem bulk_term {g : Field} {f dt : Label → ℝ}
    (m : GraphMeasures.Data b g f dt) (h : Continuity.Prefix b f dt)
    (hp : 1 ≤ p) (hc : ContinuousOn v (box b)) (ha : 0 ≤ A)
    (hb : bulk b g f p v ≤ ENNReal.ofReal A) : Term b p v (8*A) := by
  let V := v ∘ Parabolic.Graph.labels (times b) f
  have he : ContinuousOn V (Continuity.region b f) :=
    hc.comp h.continuous_inverse (fun _ hx => Parabolic.Graph.labels_mem hx)
  have he' : v =ᵐ[volume.restrict (box b)] V ∘ Φ f := by
    filter_upwards [ae_restrict_mem (GraphMeasures.measurable_box b)] with w hw
    simp only [V,Function.comp_apply,h.inverse hw]
  refine ⟨hc,by positivity,?_⟩
  rw [eLpNorm_congr_ae he',ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  exact (FirstOrder.product_lower m he hp).trans (mul_le_mul_right hb _)

end Term
end Volume

end Curvature.Initial.TrialCurvature
