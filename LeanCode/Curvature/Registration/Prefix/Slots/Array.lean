import Curvature.Registration.Prefix.Slots.Bounds

/-!
# Finite arrays of scalar remainders

For `jet:slot`, sum the simultaneous strong bounds in the Euclidean
array length. At order zero the exact array length equals that of
the original Cartan remainder, so no triangle bound for a weak norm
is required.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Connection (Mat)
open Harmonic (X)
open Temporal (Model)
open Curvature.Terminal (Word)
open Prefix (errorDerivative)
open Prefix.Slots (onSlice residual TA)
universe u v w z a b

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
    (I : Family.Base W F A)


open Prefix.Slots (signedZ Four)

namespace Family.Base

variable {ι : Type*} [Fintype ι]

def array3 (U : ι → I.cap.R.M → ℝ) :=
  I.scalar3 (fun p => ScalarRegion.arrayLength (fun i => U i p))

def arrayWeak3 (U : ι → I.cap.R.M → ℝ) :=
  I.scalarWeak3 (fun p => ScalarRegion.arrayLength (fun i => U i p))

private theorem sum_bound (u : ι → ℝ) :
    ScalarRegion.arrayLength u ≤ ∑ i, ‖u i‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [ScalarRegion.arrayLength,Real.sq_sqrt (by positivity)]
  simpa only [Real.norm_eq_abs,sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => ‖u i‖)
      (fun i _ => norm_nonneg _)

theorem array_bound {U : ι → I.cap.R.M → ℝ}
    (hu : ∀ i, SmoothScalar (𝓡∂ 4) (U i)) {B : ℝ≥0∞}
    (hb : ∀ i, I.scalar3 (U i) ≤ B) :
    I.array3 U ≤ Fintype.card ι * B := by
  let f (i : ι) (t : ℝ) (x : X) := U i (I.cap.R.Y (t,x))
  have hs : ∀ᵐ t ∂volume.restrict SpatialCap.times, ∀ i,
      eLpNorm (f i t) 3 (I.localVolume t) ≤ B := by
    refine ae_all_iff.mpr fun i => ?_
    have h := hb i
    rw [scalar3,eLpNorm_exponent_top] at h
    filter_upwards [enorm_ae_le_eLpNormEssSup
      (fun t => eLpNorm (f i t) 3 (I.localVolume t)) (volume.restrict SpatialCap.times)] with t ht
    rw [enorm_eq_self] at ht
    exact ht.trans h
  rw [array3,scalar3,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [hs,ae_restrict_mem (show MeasurableSet SpatialCap.times from measurableSet_Icc)]
    with t ht htime
  rw [enorm_eq_self]
  have hc : Continuous (fun x => I.cap.R.Y (t,x)) :=
    I.cap.R.Y_smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨htime,trivial⟩)
  have hm (i) : AEStronglyMeasurable (fun x => ‖f i t x‖) (I.localVolume t) :=
    ((hu i).mdifferentiable.continuous.comp hc).norm.aestronglyMeasurable
  refine le_trans (eLpNorm_mono_ae_real (g := fun x => ∑ i, ‖f i t x‖) ?_)
    ((Regional.Background.finite_triangle (fun i _ => hm i) (by norm_num : (1:ℝ≥0∞) ≤ 3)).trans ?_)
  · refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ ScalarRegion.arrayLength _ from Real.sqrt_nonneg _)]
    exact sum_bound (fun i => f i t x)
  · simp only [eLpNorm_norm]
    exact (Finset.sum_le_sum (fun i _ => ht i)).trans_eq (by simp)

theorem zero_array :
    I.arrayWeak3 (fun i : Four => signedZ i.1 i.2.1 i.2.2.1 i.2.2.2 I.cap.R) =
      I.cylinderWeak I.cap.R.Z := by
  have he (p : I.cap.R.M) : ScalarRegion.arrayLength
      (fun i : Four => signedZ i.1 i.2.1 i.2.2.1 i.2.2.2 I.cap.R p) =
      I.cap.R.arrayLength I.cap.R.Z p := by
    have hh (i : Slot) : Connection.sign i ^ 2 = 1 := WeylArray.sign_sq i
    simp only [ScalarRegion.arrayLength,UnitSlab.arrayLength,Four,Fintype.sum_prod_type,
      signedZ,mul_pow,hh,one_mul]
  simp only [arrayWeak3,scalarWeak3,cylinderWeak,labelLength,he]

end Family.Base
end Curvature.Registration
