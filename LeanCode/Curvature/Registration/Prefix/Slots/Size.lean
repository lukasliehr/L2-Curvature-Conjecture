import Curvature.Registration.Prefix.Slots.Products

/-!
# Scalar cylinder norms with the original measures

The strip estimates for `jet:slot` take a Lebesgue essential
supremum of slice norms over the entire unit interval. The error
at order zero uses the original weak norm.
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


namespace Family.Base

def scalar3 (f : I.cap.R.M → ℝ) :=
  eLpNorm (fun t => eLpNorm (fun x => f (I.cap.R.Y (t,x))) 3 (I.localVolume t)) ⊤
    (volume.restrict SpatialCap.times)

def scalarWeak3 (f : I.cap.R.M → ℝ) :=
  eLpNorm (fun t => Lorentz.weak (I.localVolume t) (fun x => f (I.cap.R.Y (t,x))) 3) ⊤
    (volume.restrict SpatialCap.times)

variable {ι : Type*} [Fintype ι] (U : ι → I.cap.R.M → Mat)

theorem scalar_entry (i : ι) (j k : Slot) (p : I.cap.R.M) :
    ‖U i p j k‖ ≤ I.cap.R.arrayLength U p := by
  unfold UnitSlab.arrayLength
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]
  exact (Finset.single_le_sum (f := fun c => U i p j c ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
    ((Finset.single_le_sum (f := fun d => ∑ c, U i p d c ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ d, ∑ c, U l p d c ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i)))

theorem ae_entries {q H : ℝ≥0∞} (h : I.cylinderSize U q ≤ H) :
    ∀ᵐ t ∂volume.restrict SpatialCap.times, ∀ i j k,
      eLpNorm (fun x => U i (I.cap.R.Y (t,x)) j k) q (I.localVolume t) ≤ H := by
  rw [cylinderSize,eLpNorm_exponent_top] at h
  filter_upwards [enorm_ae_le_eLpNormEssSup
    (fun t => eLpNorm (fun x => I.labelLength U (t,x)) q (I.localVolume t))
      (volume.restrict SpatialCap.times)] with t ht
  rw [enorm_eq_self] at ht
  intro i j k
  refine (eLpNorm_mono ?_).trans (ht.trans h)
  intro x
  rw [Real.norm_of_nonneg (show 0 ≤ I.labelLength U (t,x) from Real.sqrt_nonneg _)]
  exact I.scalar_entry U i j k _

theorem weak_remainder (i j k l : Slot) :
    I.scalarWeak3 (Prefix.Slots.signedZ i j k l I.cap.R) ≤ I.cylinderWeak I.cap.R.Z := by
  unfold scalarWeak3 cylinderWeak
  apply eLpNorm_mono_enorm_ae
  filter_upwards with t
  rw [enorm_eq_self,enorm_eq_self]
  apply Lorentz.weak_mono
  refine .of_forall fun x => ?_
  rw [← NNReal.coe_le_coe,coe_nnnorm,coe_nnnorm]
  have hs : ‖Connection.sign k‖ = 1 := by unfold Connection.sign; split <;> simp
  rw [Prefix.Slots.signedZ,norm_mul,hs,one_mul]
  exact (I.scalar_entry I.cap.R.Z (i,j) k l _).trans (Real.le_norm_self _)

end Family.Base
end Curvature.Registration
