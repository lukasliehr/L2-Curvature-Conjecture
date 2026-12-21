import Curvature.Registration.Family.Scalar.Slices

/-!
# The scalar bulk measure in normal labels

For `st:fm195-2:strip-energy`, integrate first on the actual
spatial section and then in the reference clock. The restricted
measure is the image of the scalar chart volume, including the
lapse. No condition on the product outside its time interval is used.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
open ScalarRegion (CutData)
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)
local notation "b₃" => (EuclideanSpace.basisFun (Fin 3) ℝ)

namespace UnitSlab

variable (R : UnitSlab true) {μ : Measure Model}

theorem Y_ae (hm : ∀ᵐ p ∂μ, p ∈ SpatialCap.slab) : AEMeasurable R.Y μ := by
  have hh : μ.restrict SpatialCap.slab = μ := Measure.restrict_eq_self_of_ae_mem hm
  exact hh ▸ R.Y_continuous.aemeasurable (μ := μ) (measurableSet_Icc.prod MeasurableSet.univ)

theorem Y_eLpNorm (hm : ∀ᵐ p ∂μ, p ∈ SpatialCap.slab) {B : Type*} [NormedAddCommGroup B]
    (f : R.M → B) (q : ℝ≥0∞) :
    eLpNorm f q (μ.map R.Y) = eLpNorm (f ∘ R.Y) q μ := by
  have hh : (μ.map R.Y).map R.normalReadout = μ := by
    rw [AEMeasurable.map_map_of_aemeasurable R.normalReadout_embedding.measurable.aemeasurable (R.Y_ae hm)]
    exact (Measure.map_congr (show R.normalReadout ∘ R.Y =ᵐ[μ] id from
      hm.mono fun _ h => R.normalReadout_Y h)).trans Measure.map_id
  have ht := R.normalReadout_embedding.eLpNorm_map_measure
    (μ := μ.map R.Y) (g := f ∘ R.Y) (p := q)
  rw [hh] at ht
  exact (eLpNorm_congr_ae (.of_forall fun x => congrArg f (R.Y_normalReadout x).symm)).trans ht.symm

end UnitSlab

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

theorem bulk_slab : ∀ᵐ p ∂I.cut.bulkMeasure, p ∈ SpatialCap.slab :=
  I.cut.ae_bulk.mono fun _ hp => I.cut_sub hp.1

theorem chart_integral {f : I.cap.R.M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (I.cap.R.Y p) ∂I.cut.bulkMeasure) =
      ∫⁻ t in I.cap.R.J.carrier, ∫⁻ x, (f (I.cap.R.Y (t,x)) * ENNReal.ofReal (I.cut.n (t,x)))
        ∂I.cut.sliceMeasure t := by
  let R := I.cut
  let Y := I.cap.R.Y
  let g (p : Model) := ENNReal.ofReal (R.density p) * f (Y p)
  let m := (volume : Measure Model).restrict R.Ω
  have ho : R.Ω ⊆ R.O := fun _ h => h.1
  have hs : R.Ω ⊆ SpatialCap.slab := ho.trans I.cut_sub
  have hy : AEMeasurable Y m :=
    (I.cap.R.Y_continuous.mono hs).aemeasurable R.compact.measurableSet
  have hw : AEMeasurable (fun p => ENNReal.ofReal (R.density p)) m :=
    ((R.smooth_density.smoothOn.continuousOn.mono ho).aemeasurable
      R.compact.measurableSet).ennreal_ofReal
  have hg : AEMeasurable (R.Ω.indicator g) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod,aemeasurable_indicator_iff R.compact.measurableSet]
    exact hw.mul (hf.comp_aemeasurable hy)
  have he : (∫⁻ p, f (I.cap.R.Y p) ∂I.cut.bulkMeasure) =
      ∫⁻ p, R.Ω.indicator g p ∂volume.prod volume := by
    rw [CutData.bulkMeasure,CutData.dV,restrict_withDensity R.compact.measurableSet,
      Measure.restrict_restrict_of_subset ho,← Measure.volume_eq_prod,
      lintegral_indicator R.compact.measurableSet]
    exact lintegral_withDensity_eq_lintegral_mul₀ hw (hf.comp_aemeasurable hy)
  rw [he,lintegral_prod _ hg,← lintegral_indicator I.cap.R.J.connected.measurableSet]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ I.cap.R.J.carrier
  · rw [indicator_of_mem ht]
    have hm := (R.pieces_compact t).measurableSet
    let j := fun x : X => (t,x)
    have hj : Continuous j := continuous_const.prodMk continuous_id
    have hu : MapsTo j (R.pieces t) R.O := fun _ hx => hx.1
    have hρ := (R.leafDensity_continuous.comp hj.continuousOn hu).aemeasurable (μ := volume) hm
    have hn := (R.smoothn.smoothOn.continuousOn.comp hj.continuousOn hu).aemeasurable
      (μ := volume) hm
    have hF := hf.comp_aemeasurable
      ((I.cap.R.Y_continuous.comp hj.continuousOn (hu.mono_right I.cut_sub)).aemeasurable
        (μ := volume) hm)
    have ht' : (fun x => R.Ω.indicator g (t,x)) = (R.pieces t).indicator (g ∘ j) := rfl
    rw [ht',lintegral_indicator hm,CutData.sliceMeasure,CutData.μ,restrict_withDensity hm,
      Measure.restrict_restrict_of_subset (R.pieces_inside t)]
    refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul₀ hρ.ennreal_ofReal
      (hF.mul hn.ennreal_ofReal)).symm
    refine setLIntegral_congr_fun hm fun x hx => ?_
    change ENNReal.ofReal (R.density (t,x)) * f (Y (t,x)) =
      ENNReal.ofReal (R.leafDensity (t,x)) *
        (f (Y (t,x)) * ENNReal.ofReal (R.n (t,x)))
    rw [R.leaf_factor hx.1,ENNReal.ofReal_mul (R.lapse _ hx.1).le]
    ac_rfl
  · rw [indicator_of_notMem ht]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    exact indicator_of_notMem (show (t,x) ∉ R.Ω from fun h => ht (I.time_sub h.1.2)) _

attribute [local instance] UnitPhase.leafCountable

theorem bulk_measure :
    I.cut.bulkMeasure.map I.cap.R.Y = I.cap.R.dV.restrict I.D := by
  apply Measure.ext_of_lintegral
  intro f hf
  let R := I.cap.R
  have hm := I.compactD.measurableSet
  have hu := R.cartan.slab.lapse_continuous.measurable.ennreal_ofReal
  have he : R.dV = R.cartan.slab.dV b₄ := rfl
  rw [lintegral_map' hf.aemeasurable (I.cap.R.Y_ae I.bulk_slab),I.chart_integral hf,
    ← lintegral_indicator hm,he,R.cartan.slab.coarea b₄ b₃ (hf.indicator hm)]
  refine setLIntegral_congr_fun R.J.connected.measurableSet fun t ht => ?_
  let a : R.J := ⟨t,ht⟩
  refine Eq.trans ?_ (R.cartan.slab.lintegral_slice b₃ a
    ((hf.indicator hm).mul hu)).symm
  have hh : (fun p : R.Slice a => (I.D.indicator f * fun q => ENNReal.ofReal (R.n q)) p.val) =
      (R.j a ⁻¹' I.D).indicator (fun p => f p.val * ENNReal.ofReal (R.n p.val)) := by
    funext p
    by_cases h : p.val ∈ I.D
    · rw [indicator_of_mem (show p ∈ R.j a ⁻¹' I.D from h),Pi.mul_apply,indicator_of_mem h]
    · rw [indicator_of_notMem (show p ∉ R.j a ⁻¹' I.D from h),Pi.mul_apply,
        indicator_of_notMem h,zero_mul]
  change _ = ∫⁻ p : R.Slice a, (I.D.indicator f * fun q => ENNReal.ofReal (R.n q)) p.val ∂R.μ a
  rw [hh,lintegral_indicator (show MeasurableSet (R.j a ⁻¹' I.D) from hm.preimage measurable_subtype_coe),← I.slice_measure,
    (I.label_embedding a).lintegral_map]
  rfl

theorem bulk_eLpNorm {B : Type*} [NormedAddCommGroup B] (f : I.cap.R.M → B) (q : ℝ≥0∞) :
    eLpNorm f q (I.cap.R.dV.restrict I.D) = eLpNorm (f ∘ I.cap.R.Y) q I.cut.bulkMeasure := by
  rw [← I.bulk_measure]
  exact I.cap.R.Y_eLpNorm I.bulk_slab f q

end Family.Base
end Curvature.Registration
