import Curvature.Initial.GraphMeasures.Density
import Curvature.Initial.GraphMeasures.Region
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Product density on the closed image of the strip

For `st:fd067-1:graph-measures`, change variables at fixed y by the
strictly increasing height. Tonelli and the Cartesian volume identity
give the formula for the whole slab, including both caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Real Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.GraphMeasures
open Parabolic.Graph
open Continuity (times box region a rho dV)

theorem measurable_box (b : ℝ) : MeasurableSet (box b) :=
  measurableSet_Icc.prod MeasurableSet.univ

namespace Data
variable {b : ℝ} {g : Field} {f dt : Label → ℝ} (h : Data b g f dt)
include h

theorem measurable : AEMeasurable (Φ f) (volume.restrict (box b)) :=
  h.smooth_graph.continuousOn.aemeasurable (measurable_box b)

omit h in
/-- The height substitution needs no quantitative lapse bound. -/
theorem unweighted_of_time (ht : TimeRegular (times b) f dt)
    (hp : ∀ w ∈ box b, 0 < dt w) (hc : IsClosed (region b f))
    (hf : AEMeasurable (Φ f) (volume.restrict (box b))) (u : Ambient → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ x in region b f, u x) = ∫⁻ w in box b, ENNReal.ofReal (dt w) * u (Φ f w) := by
  have hm : Measurable (fun z => (region b f).indicator u (pointMap z)) :=
    (hu.indicator hc.measurableSet).comp pointMap.continuous.measurable
  have hn : AEMeasurable (fun w => ENNReal.ofReal (dt w) * u (Φ f w))
      (((volume : Measure ℝ).prod volume).restrict (times b ×ˢ (univ : Set Plane))) :=
    (ht.continuous.aemeasurable (measurable_box b)).ennreal_ofReal.mul
      (hu.comp_aemeasurable hf)
  rw [← lintegral_indicator hc.measurableSet,← Continuity.volume_point.map_eq,
    lintegral_map (hu.indicator hc.measurableSet) pointMap.continuous.measurable,
    lintegral_prod _ hm.aemeasurable]
  change _ = ∫⁻ w in times b ×ˢ (univ : Set Plane), ENNReal.ofReal (dt w) * u (Φ f w)
    ∂(volume.prod volume)
  rw [setLIntegral_prod_symm _ hn,Measure.restrict_univ]
  refine lintegral_congr fun y => ?_
  have he (z : ℝ) :
      (region b f).indicator u (point y z) =
        ((fun t => f (t,y)) '' times b).indicator (fun z => u (point y z)) z := by
    rw [← at_height (b := b) (f := f) y]
    by_cases hz : point y z ∈ region b f <;> simp [hz]
  have hs : MeasurableSet ((fun t => f (t,y)) '' times b) := by
    rw [← at_height (b := b) (f := f) y]
    exact hc.measurableSet.preimage
      (pointMap.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  change (∫⁻ z, (region b f).indicator u (point y z)) = _
  simp_rw [he]
  rw [lintegral_indicator hs]
  exact lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    (f := fun t => f (t,y)) (f' := fun t => dt (t,y)) measurableSet_Icc
    (fun t hv => ht.derivative t hv y) (ht.strictMono hp y).monotoneOn
    (fun z => u (point y z))

theorem unweighted (u : Ambient → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ x in region b f, u x) = ∫⁻ w in box b, ENNReal.ofReal (dt w) * u (Φ f w) :=
  unweighted_of_time h.time h.positive h.closed_region h.measurable u hu

omit h in
theorem volume_of_time (ht : TimeRegular (times b) f dt)
    (hp : ∀ w ∈ box b, 0 < dt w) (hc : IsClosed (region b f))
    (hf : AEMeasurable (Φ f) (volume.restrict (box b))) (hg : Continuous g)
    (he : ∀ w, a g f dt w * rho g f w = dt w * √(g (Φ f w)).det)
    (u : Ambient → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ x in region b f, u x ∂dV g) =
      ∫⁻ w in box b, ENNReal.ofReal (a g f dt w * rho g f w) * u (Φ f w) := by
  have hd : Measurable (fun x => ENNReal.ofReal (√(g x).det)) :=
    hg.matrix_det.sqrt.measurable.ennreal_ofReal
  rw [dV,restrict_withDensity hc.measurableSet,
    lintegral_withDensity_eq_lintegral_mul₀ hd.aemeasurable hu.aemeasurable,
    unweighted_of_time ht hp hc hf _ (hd.mul hu)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurable_box b)] with w hw
  rw [he,ENNReal.ofReal_mul (hp w hw).le,Pi.mul_apply,mul_assoc]

theorem volume_lintegral (u : Ambient → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ x in region b f, u x ∂dV g) =
      ∫⁻ w in box b, ENNReal.ofReal (a g f dt w * rho g f w) * u (Φ f w) :=
  volume_of_time h.time h.positive h.closed_region h.measurable h.metric.continuous h.density_eq u hu

theorem volume_map :
    Measure.map (Φ f) ((volume.restrict (box b)).withDensity
      (fun w => ENNReal.ofReal (a g f dt w * rho g f w))) = (dV g).restrict (region b f) := by
  have hd : AEMeasurable (fun w => ENNReal.ofReal (a g f dt w * rho g f w))
      (volume.restrict (box b)) :=
    ((h.a_continuous.mul h.rho_continuous).aemeasurable (μ := volume)
      (measurable_box b)).ennreal_ofReal
  ext s hs
  have hi : Measurable (s.indicator (1 : Ambient → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    lintegral_map' hi.aemeasurable (h.measurable.mono' (withDensity_absolutelyContinuous _ _)),
    h.volume_lintegral _ hi]
  exact lintegral_withDensity_eq_lintegral_mul₀ hd (hi.comp_aemeasurable h.measurable)

end Data
end Curvature.Initial.GraphMeasures
