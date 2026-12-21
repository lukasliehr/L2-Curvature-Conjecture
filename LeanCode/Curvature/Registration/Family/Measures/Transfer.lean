import Curvature.Registration.Family.Measures.Section

/-!
# Transport of a fixed full optical face

For `st:fm195-2:strip-energy` and `st:a20-low-transfer-masks:balance`,
first compare the restricted section integrals with the lapse in
both coordinates. The two time disintegrations then give equality
on the entire fixed level. No coarea uniqueness argument in the
level parameter is required.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.UnitPhase.Face
open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
open Coarea NullSetting

attribute [local instance] UnitPhase.leafCountable

variable {terminal : Bool} {R : UnitSlab terminal} (P : UnitPhase R) (θ : Sphere) (v : ℝ)
    {O : Bel.OpticalChart} (T : Link R O) {Q : Bel.Phase O}
    (hu : EqOn Q.u (P.u θ ∘ T.Y) O.O)

local notation "H" => P.setting θ
local notation "K" => T.K ∩ Q.level v

include hu in
theorem weighted (r : R.J) {U : Set Model} (hm : MeasurableSet U) (hs : U ⊆ K) :
    (∫⁻ z, U.indicator (1 : Model → ℝ≥0∞) z * ENNReal.ofReal (O.n z) ∂Q.area r.val v) =
    ∫⁻ p, U.indicator (1 : Model → ℝ≥0∞) (T.read p) * ENNReal.ofReal (R.n p)
      ∂(H).sectionMeasure r.val v := by
  let μ := (H).sectionMeasure r.val v
  have he : (Q.area r.val v).restrict U = (μ.map T.read).restrict U := by
    rw [← Measure.restrict_restrict_of_subset (μ := Q.area r.val v) hs,
      section_area P θ v T r hu,Measure.restrict_restrict_of_subset hs]
  have hw : AEMeasurable (fun z => ENNReal.ofReal (O.n z)) ((μ.map T.read).restrict U) :=
    ((O.smoothn.smoothOn.continuousOn.mono
      (show U ⊆ O.O from fun _ hx => T.sub (hs hx).1)).aemeasurable hm).ennreal_ofReal
  have h₁ : (fun z => U.indicator (1 : Model → ℝ≥0∞) z * ENNReal.ofReal (O.n z)) =
      U.indicator (fun z => ENNReal.ofReal (O.n z)) := by
    ext z
    by_cases hz : z ∈ U <;> simp [hz]
  have h₂ : (fun p => U.indicator (1 : Model → ℝ≥0∞) (T.read p) * ENNReal.ofReal (R.n p)) =
      (T.read ⁻¹' U).indicator (fun p => ENNReal.ofReal (R.n p)) := by
    ext p
    by_cases hp : T.read p ∈ U <;> simp [hp]
  rw [h₁,h₂,lintegral_indicator hm,lintegral_indicator (T.measurable hm),he]
  rw [Measure.restrict_map T.measurable hm] at hw ⊢
  rw [lintegral_map' hw T.measurable.aemeasurable]
  refine setLIntegral_congr_fun (T.measurable hm) (fun p hp => ?_)
  have h := (hs hp).1
  exact congrArg ENNReal.ofReal ((T.lapse _ (T.sub h)).trans (congrArg R.n (T.right p h)))

include hu in
theorem read_measure :
    (Q.measure v).restrict K =
      (((P.μL θ v).map Subtype.val).map T.read).restrict K := by
  ext U hm
  let B := U ∩ K
  have hb : MeasurableSet B := hm.inter (T.level_compact Q v).measurableSet
  have hf : Measurable (B.indicator (1 : Model → ℝ≥0∞)) := measurable_const.indicator hb
  erw [Measure.restrict_apply hm,Measure.restrict_apply hm,
    ← lintegral_indicator_one hb,← lintegral_indicator_one hb,
    (Q.disintegrate v hf).2,lintegral_map hf T.measurable,
    lintegral_map (hf.comp T.measurable) measurable_subtype_coe]
  have hν := (H).nuL_ambient v (hf.comp T.measurable)
  refine Eq.trans ?_ hν.symm
  rw [← lintegral_indicator R.J.connected.measurableSet]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ R.J.carrier
  · rw [indicator_of_mem hs]
    exact weighted P θ v T hu ⟨s,hs⟩ hb inter_subset_right
  · rw [indicator_of_notMem hs,area_reference v T hs Q,lintegral_zero_measure]

include hu in
theorem transfer :
    ((Q.measure v).restrict K).map T.Y =
      ((P.μL θ v).restrict (Subtype.val ⁻¹' (T.Y '' T.K))).map Subtype.val := by
  let f := T.read ∘ (Subtype.val : P.face θ v → R.M)
  have hf : Measurable f := T.measurable.comp measurable_subtype_coe
  have hs : f ⁻¹' K = Subtype.val ⁻¹' (T.Y '' T.K) := by
    rw [T.image_eq]
    ext x
    refine ⟨fun h => h.1,fun h => ⟨h,T.sub h,?_⟩⟩
    change Q.u (T.read x.val) = v
    rw [hu (T.sub h),Function.comp_apply,T.right _ h]
    exact x.property
  have he : (Q.measure v).restrict K = ((P.μL θ v).restrict (f ⁻¹' K)).map f := by
    rw [read_measure P θ v T hu,Measure.map_map T.measurable measurable_subtype_coe,
      Measure.restrict_map hf (T.level_compact Q v).measurableSet]
  have hY : AEMeasurable T.Y ((Q.measure v).restrict K) :=
    (T.smooth.continuousOn.mono (show K ⊆ O.O from fun _ h => T.sub h.1)).aemeasurable
      (T.level_compact Q v).measurableSet
  rw [he] at hY ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hY hf.aemeasurable,← hs]
  exact Measure.map_congr ((ae_restrict_mem (hf (T.level_compact Q v).measurableSet)).mono
    fun _ h => T.right _ h.1)

end Curvature.Registration.UnitPhase.Face
