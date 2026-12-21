import Curvature.Registration.Family.Energy.Apply
import Curvature.Registration.Family.Energy.Input
import Curvature.Registration.Family.Energy.Slices
import Curvature.Registration.Family.Scalar.Quantities

/-!
# Scalar strip estimates in the original reference variables

The norms in `st:fm195-2:strip-energy` use the actual slice and face
measures of the signed development. Time outside the short interval
does not contribute to any of the suprema. The entry estimate retains
the explicit factor four pi.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family.Base

open Extension.Classical (Choices Setup)
open Regional.Contraction (fullFace)
open ScalarRegion (arrayLength)
open Energy

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ)

def valueSize :=
  ⨆ t : I.cap.R.J, eLpNorm ((fun p => arrayLength (fun i => z i p)) ∘ I.cap.R.j t) 2
    ((I.cap.R.μ t).restrict (I.cap.R.j t ⁻¹' I.D))

def energySize := ScalarRegion.energy I.cap.R.cartan I.D z

def faceSize := ⨆ i, ⨆ θ, ⨆ v, fullFace (I.cap.B.phases i) I.D z θ v

structure EnergyBounds (B : ℝ) : Prop where
  source : I.sourceNorm z < ⊤
  derivatives : I.energySize z < ⊤
  faces : I.faceSize z < ⊤
  values : I.valueSize z < ⊤
  value : I.valueSize z ≤ ENNReal.ofReal B * (I.inputNorm z + I.energySize z)
  energy : I.energySize z + I.faceSize z ≤ ENNReal.ofReal B * (I.inputNorm z + I.sourceNorm z)
  entry : ∀ i j, I.entryNorm z i j ≤
    ENNReal.ofReal (max 1 (max F.C' M)) *
      (ENNReal.ofReal (4*π*η) * I.faceSize z + ENNReal.ofReal (η^2) * I.energySize z)

theorem estimate_of_faces (hz : I.Smooth z) (hη : η ≤ threshold F.C' M)
    (hf : I.frame.flux (I.field z hz) I.optics = I.faceSize z) :
    I.EnergyBounds z (factor F.Λ) := by
  have hc : ∀ i θ r, fullFace (I.cap.B.phases i) I.D z θ r ≤
      I.frame.flux (I.field z hz) I.optics := by
    intro i θ r
    rw [hf,faceSize]
    refine le_iSup_of_le i (le_iSup_of_le θ ?_)
    exact le_iSup _ r
  have h := I.estimate_of_transfers z hz hη I.bulk_measure (I.energy_eq z hz).le hc (I.Kj_eq z hz)
  have he : I.energySize z = I.frame.E (I.field z hz) := I.energy_eq z hz
  have hv : I.valueSize z = (I.field z hz).V := I.value_norm z hz
  refine ⟨h.source,he.trans_lt h.derivatives,hf.symm.trans_lt h.faces,hv.trans_lt h.values,?_,?_,?_⟩
  · rw [hv,he,← I.input_norm z hz]
    exact h.value
  · rw [he,← hf,← I.input_norm z hz]
    exact h.energy
  · rw [he,← hf]
    exact h.entry

end Curvature.Registration.Family.Base
