import Curvature.Registration.Family.Energy.Source
import Curvature.Registration.Family.Scalar.Slices

/-!
# Slice and source sizes in the reference measure

For `st:fm195-2:strip-energy`, the inner norms are the L² norms of
the original value array and the signed scalar wave operator. Their
identifications hold at every time. Only after finiteness of the
source on each slice do we use the ordinary real L¹ time norm.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Temporal (Model)
open Extension.Classical (Choices Setup)
open ScalarRegion (arrayLength)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ) (hz : I.Smooth z)

theorem value_norm :
    (⨆ t : I.cap.R.J, eLpNorm
      ((fun p => arrayLength (fun i => z i p)) ∘ I.cap.R.j t) 2
      ((I.cap.R.μ t).restrict (I.cap.R.j t ⁻¹' I.D))) =
      (I.field z hz).V := by
  rw [I.sup_eLpNorm]
  rfl

def sourceAt (t : I.cap.R.J) :=
  eLpNorm ((fun p => arrayLength (fun i => I.cap.R.C.box (z i) p)) ∘ I.cap.R.j t) 2
    ((I.cap.R.μ t).restrict (I.cap.R.j t ⁻¹' I.D))

theorem sourceAt_eq (t : I.cap.R.J) :
    I.sourceAt z t = I.cut.sliceSize (I.frame.sourceSq (I.field z hz)) t.val := by
  rw [sourceAt,I.slice_eLpNorm]
  apply eLpNorm_congr_ae
  filter_upwards [I.cut.ae_slice t.val] with x hx
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (I.scalar_source z hz i (Or.inl hx)).symm)

include hz in
theorem finite_sourceAt (t : I.cap.R.J) : I.sourceAt z t < ⊤ := by
  rw [I.sourceAt_eq z hz t]
  exact ((I.frame.square_source (I.field z hz)).slice t.val).1

theorem sourceNorm_eq :
    I.sourceNorm z = eLpNorm (fun t =>
      if ht : t ∈ I.cut.J then (I.sourceAt z (I.refTime ⟨t,ht⟩)).toReal else 0)
      1 (volume.restrict I.cut.J) := by
  unfold sourceNorm ScalarRegion.CutData.L1L2
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [dif_pos ht,sourceAt,I.slice_eLpNorm]
  rfl

end Curvature.Registration.Family.Base
