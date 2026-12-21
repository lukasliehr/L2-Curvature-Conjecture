import Curvature.Registration.Family.Energy.Acceleration
import Curvature.Registration.Family.Scalar.Frame

/-!
# The wave source on a registered strip

For `st:fm195-2:strip-energy`, take the metric trace on the original
reference manifold and use Lebesgue time in the outer norm. The
restriction to the signed normal chart commutes with the wave operator
at both caps. No comparison of different sources by an inequality occurs.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Temporal (Model)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} (z : ι → I.cap.R.M → ℝ) (hz : I.Smooth z)

theorem scalar_source (i : ι) {p : Model} (hp : p ∈ I.cut.Ω ∪ I.cut.Γ) :
    I.frame.source ((I.field z hz).z i) p = I.cap.R.C.box (z i) (I.cap.R.Y p) := by
  have hm := I.cut.union_subset hp
  have h : ∀ᶠ q in 𝓝 (I.cap.R.Y p), ∃ u U, ScalarRepresentative L (z i) q q u U := by
    obtain ⟨V,ho,hs,hh⟩ := hz
    have hV := hs (I.image_eq ▸ mem_image_of_mem I.cap.R.Y hp)
    exact (ho.eventually_mem hV).mono fun q hq => hh i q hq q (mem_extChartAt_source q)
  exact Energy.source_pullback I.cap.R I.frame I.cut_sub hm
    ((I.field z hz).smooth i p hp) h (fun _ hp => I.frame_push hp)
    (fun j => I.D_frame hm j j)

variable [Fintype ι]

def sourceNorm :=
  I.cut.L1L2 (fun p => ∑ i, I.cap.R.C.box (z i) (I.cap.R.Y p) ^ 2)

theorem source_norm : I.frame.G₁ (I.field z hz) = I.sourceNorm z := by
  unfold ScalarRegion.Frame.G₁ sourceNorm ScalarRegion.CutData.L1L2
  apply eLpNorm_congr_ae
  refine .of_forall fun t => congrArg ENNReal.toReal ?_
  unfold ScalarRegion.CutData.sliceSize ScalarRegion.Energy.rootSize
  apply eLpNorm_congr_ae
  filter_upwards [I.cut.ae_slice t] with x hx
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (I.scalar_source z hz i (Or.inl hx)))

theorem acceleration_pullback {p : Model} (hp : p ∈ I.cut.O) :
    Real.sqrt (I.frame.accSq p) = I.cap.R.logLength (I.cap.R.Y p) :=
  Energy.acc_sq I.cap.R I.frame I.cut_sub hp rfl (I.frame_push hp)

end Curvature.Registration.Family.Base
