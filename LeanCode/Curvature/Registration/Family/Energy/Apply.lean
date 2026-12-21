import Curvature.Registration.Family.Energy.Estimate
import Curvature.Registration.Family.Energy.Graph
import Curvature.Registration.Family.Scalar.Optical
import Curvature.Regional.Contraction.Signed

/-!
# Applying the scalar estimate on a registered strip

For `st:fm195-2:strip-energy`, use the original signed witness for all
matrix entries. One uniform bound covers the acceleration and each
of the three contracted columns, with the spatial sum inside the norm.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family

open Extension.Classical (Choices Setup)
open Regional.Contraction (entryField secondField fullFace)
open Energy

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ) (hz : I.Smooth z)

namespace Base

def entryNorm (i j : Slot) :=
  eLpNorm (entryField I.cap.R.C i j z) 2 (I.cap.R.dV.restrict I.D)

/-- All four sizes use the original normal labels. The energy and
flux are actual suprema. The input uses the entire open past graph. -/
structure StripEstimate (B : ℝ) : Prop where
  source : I.sourceNorm z < ⊤
  derivatives : I.frame.E (I.field z hz) < ⊤
  faces : I.frame.flux (I.field z hz) I.optics < ⊤
  values : (I.field z hz).V < ⊤
  value : (I.field z hz).V ≤
    ENNReal.ofReal B * ((I.field z hz).fullI + I.frame.E (I.field z hz))
  energy : I.frame.E (I.field z hz) + I.frame.flux (I.field z hz) I.optics ≤
    ENNReal.ofReal B * ((I.field z hz).fullI + I.sourceNorm z)
  entry : ∀ i j, I.entryNorm z i j ≤
    bound F.C' M η (I.frame.E (I.field z hz)) (I.frame.flux (I.field z hz) I.optics)

theorem estimate_of_transfers (hη : η ≤ threshold F.C' M)
    (hμ : I.cut.bulkMeasure.map I.cap.R.Y = I.cap.R.dV.restrict I.D)
    (he : ScalarRegion.energy I.cap.R.cartan I.D z ≤ I.frame.E (I.field z hz))
    (hf : ∀ i θ r, fullFace (I.cap.B.phases i) I.D z θ r ≤
      I.frame.flux (I.field z hz) I.optics)
    (hk : ∀ j, I.frame.Kj (I.field z hz) j =
      eLpNorm (secondField I.cap.R.C j z) 2 (I.cap.R.dV.restrict I.D)) :
    I.StripEstimate z hz (factor F.Λ) := by
  have Hη : η ∈ Ioc (0:ℝ) (threshold F.C' M) := ⟨A.size.1,hη⟩
  have hm := A.comparison
  have hs : 2*M*η ≤ 1/2 := by linarith only [(small hm Hη).2.1]
  have ha := (acceleration I.cap.R I.frame I.cut_sub rfl
    (fun p hp => I.frame_push hp) hμ).trans I.fields.acceleration
  have hentry (i j : Slot) : I.entryNorm z i j ≤
      bound F.C' M η (I.frame.E (I.field z hz)) (I.frame.flux (I.field z hz) I.optics) := by
    refine (Regional.Contraction.signed_entry I.cap.B hm A.size.1 hs i j
      I.compactD (I.smoothNear hz) he hf).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_coefficient F.C' M).2) _
  have hsecond (j : Spatial) : I.frame.Kj (I.field z hz) j ≤
      bound F.C' M η (I.frame.E (I.field z hz)) (I.frame.flux (I.field z hz) I.optics) := by
    rw [hk j,Regional.Contraction.second_eq,eLpNorm_neg]
    exact hentry 0 j.succ
  have h := estimate F.one_le hm Hη I.frame (I.field z hz) I.optics I.tilt_eq ha F.C'_ge hsecond
  rw [I.source_norm z hz] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,hentry⟩

end Base
end Curvature.Registration.Family
