import Curvature.Registration.Family.Scalar.Comparison
import Curvature.Registration.Family.Measures

/-!
# Scalar norms of the registered strip

For `st:fm195-2:strip-energy`, each restricted optical level
uses the original phase, spatial projection, generator and induced
measure. The outer supremum ranges over both full branches, every
unit angle and every real level value.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Temporal (Model)
open Angular (Sphere)
open Extension.Classical (Choices Setup)
open Regional.Contraction (fullFace)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ) (hz : I.Smooth z)

theorem face_measure (P : UnitPhase I.cap.R) (θ : Sphere) (v : ℝ) :
    (I.faceMeasure P θ v).map I.cap.R.Y =
      ((P.μL θ v).restrict (Subtype.val ⁻¹' I.D)).map Subtype.val := by
  rw [I.D_eq]
  exact P.scalar_face_of_metric θ v (I.optical P θ v) I.cut_sub rfl rfl rfl rfl

theorem optical_eq (P : UnitPhase I.cap.R) (θ : Sphere) (v : ℝ) :
    I.frame.opticalSize (I.field z hz) (I.optical P θ v) = fullFace P I.D z θ v :=
  I.optical_eq_of_measure z hz P θ v (I.face_measure P θ v)

theorem flux_eq :
    I.frame.flux (I.field z hz) I.optics =
      ⨆ i, ⨆ θ, ⨆ v, fullFace (I.cap.B.phases i) I.D z θ v :=
  I.flux_eq_of_measure z hz fun i θ v => I.face_measure (I.cap.B.phases i) θ v

theorem fullFace_le (i : Fin 2) (θ : Sphere) (v : ℝ) :
    fullFace (I.cap.B.phases i) I.D z θ v ≤ I.frame.flux (I.field z hz) I.optics := by
  rw [I.flux_eq]
  exact le_iSup_of_le i (le_iSup_of_le θ (le_iSup_of_le v le_rfl))

end Curvature.Registration.Family.Base
