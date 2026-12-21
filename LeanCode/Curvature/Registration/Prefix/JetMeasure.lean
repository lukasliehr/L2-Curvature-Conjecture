import Curvature.Registration.Prefix.JetMeasure.Section
import Curvature.Registration.Family.Scalar.Comparison
import Curvature.Registration.Family.Member.Flux

/-!
# The unweighted face on the actual registered region

Lemma 130.16 (`jet:flux`). Integrate the fixed-time area equalities
without inserting a lapse. Only after identifying the full face do
we restrict to the closed region and return to the reference manifold.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Angular (Sphere)
open Temporal (Model)
open Family (unweightedMeasure)

namespace UnitPhase.JetMeasure

variable {R : UnitSlab true} (P : UnitPhase R) (θ : Sphere) (v : ℝ)
    {p : SpatialCap.Parameters} {C : SpatialCap.Cylinder p} (H : SpatialCap.Face C)
    (hg : C.g = R.coordMetric)
    (hl : H.level = {z ∈ SpatialCap.slab | P.u θ (R.Y z) = v})

include hg hl in
theorem read :
    ((unweightedMeasure P θ v).map Subtype.val).map R.normalReadout = H.measure := by
  ext U hU
  have hf : Measurable (U.indicator (1 : Model → ℝ≥0∞)) := measurable_const.indicator hU
  erw [← lintegral_indicator_one hU,← lintegral_indicator_one hU,
    lintegral_map hf R.normalReadout_embedding.measurable,
    lintegral_map (hf.comp R.normalReadout_embedding.measurable) measurable_subtype_coe,
    Family.unweighted_integral P θ v (hf.comp R.normalReadout_embedding.measurable),
    H.measure_integral hf]
  exact setLIntegral_congr_fun R.J.connected.measurableSet fun t ht =>
    section_integral P θ v H hg hl ⟨t,ht⟩ hf

include hg hl in
theorem restrict {K : Set Model} (hm : MeasurableSet K) (hs : K ⊆ SpatialCap.slab) :
    (H.measure.restrict K).map R.Y =
      ((unweightedMeasure P θ v).restrict (Subtype.val ⁻¹' (R.Y '' K))).map Subtype.val := by
  let F := R.normalReadout ∘ (Subtype.val : P.face θ v → R.M)
  have hf : Measurable F := R.normalReadout_embedding.measurable.comp measurable_subtype_coe
  have he : H.measure.restrict K = ((unweightedMeasure P θ v).restrict (F ⁻¹' K)).map F := by
    rw [← read P θ v H hg hl,Measure.map_map R.normalReadout_embedding.measurable measurable_subtype_coe,
      Measure.restrict_map hf hm]
  have hY := (R.Y_continuous.mono hs).aemeasurable (μ := H.measure) hm
  rw [he] at hY ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hY hf.aemeasurable,← R.Y_preimage hs]
  exact Measure.map_congr (.of_forall fun x => R.Y_normalReadout x.val)

end UnitPhase.JetMeasure

namespace Family.Base

open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) (C : Comparison I.cap.B I.G I.size)
    (i : Fin 2) (θ : Sphere) (v : ℝ)

theorem unweighted_face_measure :
    ((C.faces i θ v).measure.restrict C.setting.region.Ω).map I.cap.R.Y =
      ((unweightedMeasure (I.cap.B.phases i) θ v).restrict (Subtype.val ⁻¹' I.D)).map Subtype.val := by
  rw [← I.comparison_Ω C,I.D_eq]
  exact UnitPhase.JetMeasure.restrict _ θ v (C.faces i θ v) rfl (C.face_level i θ v)
    I.cut.compact.measurableSet (fun _ h => I.cut_sub h.1)

end Family.Base
end Curvature.Registration
