import Curvature.Registration.Family.Scalar.Frame
import Curvature.Registration.Family.Scalar.Bulk
import Curvature.Regional.Contraction

/-!
# Scalar energy and contracted second-form entries

For `st:fm195-2:strip-energy`, take the Euclidean square sum in
the original frame. Slice energies, bulk contractions and every
matrix entry refer to the same ambient field at the same point.
The transfer works for arbitrary extended norms and empty arrays.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Temporal (Model)
open Extension.Classical (Choices Setup)
open ScalarRegion (CutData Frame partialLength)
open Regional.Contraction (secondField entryField pair_apply)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ) (hz : I.Smooth z)

theorem partial_eq {p : Model} (hp : p ∈ I.cut.Ω) :
    Real.sqrt (I.frame.partialSq (I.field z hz) p) =
      partialLength I.cap.R.C z (I.cap.R.Y p) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun m _ => ?_)
  rw [I.normal_derivative z hz m (Or.inl hp)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (I.spatial_derivative z hz m (Or.inl hp) i))

theorem energy_eq :
    ScalarRegion.energy I.cap.R.cartan I.D z = I.frame.E (I.field z hz) := by
  change (⨆ t : I.cap.R.J, eLpNorm ((partialLength I.cap.R.C z) ∘ I.cap.R.j t) 2
    ((I.cap.R.μ t).restrict (I.cap.R.j t ⁻¹' I.D))) = _
  rw [I.sup_eLpNorm]
  apply iSup_congr
  intro t
  exact eLpNorm_congr_ae ((I.cut.ae_slice t.val).mono fun _ hp => (I.partial_eq z hz hp).symm)

theorem contraction_eq (j : Spatial) {p : Model} (hp : p ∈ I.cut.Ω) :
    Real.sqrt (I.frame.contractionSq (I.field z hz) j p) =
      ‖secondField I.cap.R.C j z (I.cap.R.Y p)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (secondField _ _ _ _)),EuclideanSpace.real_norm_sq_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun m _ => congrArg (· ^ 2) ?_)
  rw [secondField,pair_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [I.k_eq hp.1,I.spatial_derivative z hz m (Or.inl hp)]
  rfl

theorem Kj_eq (j : Spatial) :
    I.frame.Kj (I.field z hz) j =
      eLpNorm (secondField I.cap.R.C j z) 2 (I.cap.R.dV.restrict I.D) := by
  rw [I.bulk_eLpNorm,← eLpNorm_norm]
  exact eLpNorm_congr_ae (I.cut.ae_bulk.mono fun _ hp => I.contraction_eq z hz j hp)

theorem Kj_entry (j : Spatial) :
    I.frame.Kj (I.field z hz) j =
      eLpNorm (entryField I.cap.R.C 0 j.succ z) 2 (I.cap.R.dV.restrict I.D) := by
  rw [I.Kj_eq,Regional.Contraction.second_eq,eLpNorm_neg]

end Curvature.Registration.Family.Base
