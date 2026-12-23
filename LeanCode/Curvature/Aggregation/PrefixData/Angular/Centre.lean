import Curvature.Aggregation.PrefixData.Angular.FirstOrder

/-!
# The centre norms in the labels of the signed prefixes

For `st:fd147-3:rays`. The angular records take the centre norm over the initial points of the rays
with the measure `dv dA_{0,v,ν}`. In the labels of a transported chart with the comparison `K` the
area is `J dy` with `J ≥ 1/K`, and the curves of the chart are the same rays. So the norm
`L²_z L^∞_t` in the labels costs the factor `√K`, for every field.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.Buffer (AngularCap)
open Optical.NormalData (Event Sign minus)
open Optical.PhaseSlab (OpticalSlab)
open Strategy.Provisional
open TransportCap (Plane)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

section Record
variable {P : Optical.Buffer.Preparation p} {F : Buffer.CapChoices} {S h η I₀ cs : ℝ} {j : ℕ}
    (R : AngularCap P F S h η I₀ cs j)

/-- The curves of a record on the product of a datum with `u_-` are the rays of the datum. -/
theorem record_ray {T : TransportedDatum S} {Λ : ℝ} {D : UniformDatum T Λ}
    (hR : R.toOpticalSlab = (D.buffer minus).toOpticalSlab) (θ : Sphere) (x₀ : Space) :
    IsRay T minus θ (T.v minus (0,x₀) θ) fun t => (R.rayPoint θ x₀ t).2 where
  initial := by
    have h₁ : (R.rayPoint θ x₀ 0).2 = x₀ := congrArg Prod.snd (R.rayPoint_spec θ x₀).1
    exact congrArg (fun x => T.v minus (0,x) θ) h₁
  velocity t ht := by
    have key : ∀ Q : OpticalSlab S Space, R.toOpticalSlab = Q →
        HasDerivWithinAt (R.rayPoint θ x₀) (Q.slab.n (R.rayPoint θ x₀ t) •
          Q.phase.L (R.rayPoint θ x₀ t) θ) (Icc 0 S) t := by
      rintro _ rfl
      exact (R.rayPoint_spec θ x₀).2.2 t ht
    have h₁ := key _ hR
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt t h₁
    refine h₂.congr_deriv ?_
    exact (congrArg Prod.snd
      (generator_velocity (T := T) (σ := minus) (θ := θ) (p := R.rayPoint θ x₀ t) ht)).symm

/-- The measure of the ray labels through the areas of the sections of the phase at time zero. -/
theorem record_measure {Q : OpticalSlab S Space} (hR : R.toOpticalSlab = Q) (θ : Sphere)
    {H : ℝ × Space → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂R.rayMeasure θ = ∫⁻ v, ∫⁻ x, H (v,x) ∂PhaseSlab.sectionArea Q.phase 0 v θ := by
  subst hR
  exact R.lintegral_rayMeasure θ hH

end Record

namespace Base.IsSigned

variable {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C μ ε}
    {Λ : ℝ} {h : UniformDatum X.T Λ} {L : LabelCharts h} {K : ℝ} {hK : 1 ≤ K} {κ : CapConstants}
    {s : ∀ j, CapSystem κ j} {σ : Sign}
    {Z : SignedPrefix (C.signedChoices hK κ) X.S X.record.q.η} (hZ : X.IsSigned L hK s σ Z)
    {P : Optical.Buffer.Preparation p} {F : Buffer.CapChoices} {h' η I₀ cs : ℝ} {j : ℕ}
    (R : AngularCap P F X.S h' η I₀ cs j)
    (hR : R.toOpticalSlab = (h.buffer minus).toOpticalSlab)

section Labels
include hK

/-- The initial points of the curves of a transported chart are Borel embedded labels. -/
theorem label_embedding (Z : SignedPrefix (C.signedChoices hK κ) X.S X.record.q.η) (θ : Sphere) :
    MeasurableEmbedding fun z : ℝ × Plane => (z.1,(Z.charts.chart θ).x 0 z) := by
  have h₀ : (0:ℝ) ∈ Icc 0 X.S := zero_time X.T
  refine Continuous.measurableEmbedding
    (continuous_fst.prodMk ((Z.charts.chart θ).smooth_x 0 h₀).continuous) fun z w hzw => ?_
  have h₁ : (Z.charts.chart θ).x 0 z = (Z.charts.chart θ).x 0 w := congrArg Prod.snd hzw
  have h₂ := (Z.charts.chart θ).right 0 h₀ z
  rw [h₁,(Z.charts.chart θ).right 0 h₀ w] at h₂
  exact Prod.ext (Prod.mk.inj hzw).1 h₂.symm

end Labels

include hZ hR

/-- The Lebesgue measure of the labels is at most `K` times the measure of the records. -/
theorem label_measure (θ : Sphere) :
    (volume : Measure (ℝ × Plane)).map (fun z => (z.1,(Z.charts.chart θ).x 0 z)) ≤
      ENNReal.ofReal K • R.rayMeasure θ := by
  have h₀ : (0:ℝ) ∈ Icc 0 X.S := zero_time X.T
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have he := label_embedding Z θ
  refine Measure.le_iff.mpr fun B hB => ?_
  have hB' : Measurable (B.indicator (1 : ℝ × Space → ℝ≥0∞)) := measurable_one.indicator hB
  have h₁ : (volume : Measure (ℝ × Plane)).map (fun z => (z.1,(Z.charts.chart θ).x 0 z)) B =
      ∫⁻ v, ∫⁻ y, B.indicator 1 (v,(Z.charts.chart θ).x 0 (v,y)) := by
    rw [← lintegral_indicator_one hB,lintegral_map hB' he.measurable,Measure.volume_eq_prod]
    exact lintegral_prod (fun z : ℝ × Plane => B.indicator (1 : ℝ × Space → ℝ≥0∞)
      (z.1,(Z.charts.chart θ).x 0 z)) (hB'.comp he.measurable).aemeasurable
  have h₂ : R.rayMeasure θ B = ∫⁻ v, ∫⁻ y,
      ENNReal.ofReal ((Z.charts.chart θ).areaDensity 0 (v,y)) *
        B.indicator 1 (v,(Z.charts.chart θ).x 0 (v,y)) := by
    rw [← lintegral_indicator_one hB,record_measure R hR θ hB']
    refine lintegral_congr fun v => ?_
    have hr : TransportCap.Regular Z.datum.slab (Z.phase.phase θ) :=
      TransportCap.of_phase Z.phase (mem_univ θ)
    have h₃ : PhaseSlab.sectionArea (h.buffer minus).toOpticalSlab.phase 0 v θ =
        TransportCap.area Z.datum.slab (Z.phase.phase θ) 0 v :=
      (hZ.area_eq h₀ v θ).symm.trans (TransportCap.area_phase Z.phase (mem_univ θ) 0 v).symm
    rw [h₃]
    exact (Z.charts.chart θ).toSliceChart.lintegral_section hr h₀ v
      (hB'.comp (measurable_const.prodMk measurable_id'))
  rw [h₁,Measure.smul_apply,smul_eq_mul,h₂,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hK₀.le]
  refine le_mul_of_one_le_left bot_le ?_
  have h₄ := ((Z.charts.chart θ).areaDensity_bounds hK h₀ (v,y)).1
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1:ℝ) = K * K⁻¹ := (mul_inv_cancel₀ hK₀.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h₄ hK₀.le

/-- The curves of the chart are the ones of the record through their initial points. -/
theorem label_point (θ : Sphere) (z : ℝ × Plane) {t : ℝ} (ht : t ∈ Icc 0 X.S) :
    R.rayPoint θ ((Z.charts.chart θ).x 0 z) t = (t,(Z.charts.chart θ).x t z) := by
  obtain ⟨G,G',hG⟩ := h.exists_flow minus θ
  have h₁ := UniformDatum.ray_flow hG (record_ray R hR θ ((Z.charts.chart θ).x 0 z)) ht
  have h₂ := UniformDatum.ray_flow hG (hZ.ray θ z) ht
  have h₃ : (R.rayPoint θ ((Z.charts.chart θ).x 0 z) 0).2 = (Z.charts.chart θ).x 0 z :=
    congrArg Prod.snd (R.rayPoint_spec θ _).1
  refine Prod.ext rfl ?_
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  exact congrArg (fun x => G (t,x)) h₃

/-- **The centre norm.** The norm `L²_z L^∞_t` in the labels of the transported chart is at most
`√K` times the one of the record, for every field. -/
theorem chart_norm (θ : Sphere) {W : Type*} [NormedAddCommGroup W] (H : ℝ × Space → W) :
    (Z.charts.chart θ).R H ≤ ENNReal.ofReal √K * R.mixed θ 2 ⊤ H := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h₁ : (Z.charts.chart θ).R H = eLpNorm (fun z : ℝ × Space =>
      eLpNorm (fun t => H (R.rayPoint θ z.2 t)) ⊤ (volume.restrict (Icc 0 X.S))) 2
        ((volume : Measure (ℝ × Plane)).map fun z => (z.1,(Z.charts.chart θ).x 0 z)) := by
    rw [(label_embedding Z θ).eLpNorm_map_measure]
    refine congrArg (eLpNorm · 2 _) (funext fun z => ?_)
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact congrArg H (hZ.label_point R hR θ z ht).symm
  rw [h₁]
  refine (eLpNorm_mono_measure _ (hZ.label_measure R hR θ)).trans_eq ?_
  rw [eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top,smul_eq_mul]
  refine congrArg (· * _) ?_
  rw [ENNReal.ofReal_rpow_of_nonneg hK₀ (by positivity),Real.sqrt_eq_rpow]
  norm_num

end Base.IsSigned
end Curvature.Aggregation.PrefixData
