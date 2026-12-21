import Curvature.Registration.Family.Scalar.Quantities
import Curvature.Registration.Family.Scalar.Optical
import Curvature.Regional.Contraction.Full

/-!
# Projected flux in the same angular family

For `st:fm195-2:strip-energy`, the generator direction, all three
frame components of the spatial normal and the entire projected
array agree pointwise. The measure transfer can therefore use
arbitrary representatives of the restricted scalar derivatives.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Temporal (Model)
open Angular (Sphere)
open Extension.Classical (Choices Setup)
open ScalarRegion (CutData Frame derivativeLength fullDerivative normalEntry)
open Regional.Contraction (fullFace)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ) (hz : I.Smooth z)
    (P : UnitPhase I.cap.R) (θ : Sphere) (v : ℝ)

theorem normal_entry {p : Model} (hp : p ∈ I.cut.O) :
    I.frame.entry p ((I.optical P θ v).phase.L p) =
      normalEntry I.cap.R.C (I.cap.R.Y p) (P.L θ (I.cap.R.Y p)) := by
  funext i
  rw [Frame.entry,normalEntry]
  change I.cap.R.coordMetric p (_ - I.cap.R.coordT p) _ = _
  rw [I.cap.R.coordMetric_apply,map_sub,I.optical_push P θ v hp,
    I.cap.R.coordT_push (I.cut_sub hp),I.frame_push hp]

theorem face_length {p : Model} (hp : p ∈ I.cut.Ω) :
    Real.sqrt (I.frame.faceSq (I.field z hz) (I.optical P θ v) p) =
      derivativeLength (fullDerivative I.cap.R.C z (I.cap.R.Y p) (P.L θ (I.cap.R.Y p))) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun m _ => ?_)
  have he : (fun i : Spatial => (I.field z hz).d m p (I.frame.e p i.succ)) =
      I.cap.R.C.d (z m) (I.cap.R.Y p) := funext (I.spatial_derivative z hz m (Or.inl hp))
  rw [I.d_eq z hz m (Or.inl hp),I.optical_push P θ v hp.1,I.normal_entry P θ v hp.1,he]
  rfl

def faceMeasure := (I.optical P θ v).measure.restrict (I.cut.Ω ∩ (I.optical P θ v).level)

theorem ae_face : ∀ᵐ p ∂I.faceMeasure P θ v, p ∈ I.cut.Ω := by
  let o := I.optical P θ v
  have hm : MeasurableSet (I.cut.Ω ∩ o.level) :=
    I.cut.compact.measurableSet.inter (o.phase.measurable_level o.v)
  exact (ae_restrict_mem hm).mono fun _ hp => hp.1

theorem optical_eq_of_measure
    (hm : (I.faceMeasure P θ v).map I.cap.R.Y =
      ((P.μL θ v).restrict (Subtype.val ⁻¹' I.D)).map Subtype.val) :
    I.frame.opticalSize (I.field z hz) (I.optical P θ v) = fullFace P I.D z θ v := by
  let f (p : I.cap.R.M) := derivativeLength (fullDerivative I.cap.R.C z p (P.L θ p))
  have hs : ∀ᵐ p ∂I.faceMeasure P θ v, p ∈ SpatialCap.slab :=
    (I.ae_face P θ v).mono fun _ hp => I.cut_sub hp.1
  have he : MeasurableEmbedding (Subtype.val : P.face θ v → I.cap.R.M) :=
    MeasurableEmbedding.subtype_coe (measurableSet_eq_fun
      (Coarea.scalar_contMDiff (P.setting θ).smooth_u).continuous.measurable measurable_const)
  change _ = eLpNorm (f ∘ Subtype.val) 2 ((P.μL θ v).restrict (Subtype.val ⁻¹' I.D))
  rw [← he.eLpNorm_map_measure,← hm,I.cap.R.Y_eLpNorm hs]
  exact eLpNorm_congr_ae ((I.ae_face P θ v).mono fun _ hp => I.face_length z hz P θ v hp)

theorem flux_eq_of_measure
    (hm : ∀ i θ v, let P := I.cap.B.phases i
      (I.faceMeasure P θ v).map I.cap.R.Y =
        ((P.μL θ v).restrict (Subtype.val ⁻¹' I.D)).map Subtype.val) :
    I.frame.flux (I.field z hz) I.optics =
      ⨆ i, ⨆ θ, ⨆ v, fullFace (I.cap.B.phases i) I.D z θ v := by
  have he (i : Fin 2) (θ : Sphere) (v : ℝ) :
      I.frame.opticalSize (I.field z hz) (I.optics (i,θ,v)) =
        fullFace (I.cap.B.phases i) I.D z θ v :=
    I.optical_eq_of_measure z hz _ θ v (hm i θ v)
  refine le_antisymm (iSup_le ?_) (iSup_le fun i => iSup_le fun θ => iSup_le fun v => ?_)
  · rintro ⟨i,θ,v⟩
    exact le_iSup_of_le i (le_iSup_of_le θ (le_iSup_of_le v (he i θ v).le))
  · exact le_iSup_of_le (i,θ,v) (he i θ v).ge

end Curvature.Registration.Family.Base
