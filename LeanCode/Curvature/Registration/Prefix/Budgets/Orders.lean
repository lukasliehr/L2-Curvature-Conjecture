import Curvature.Registration.Prefix.Budgets.Cylinder

/-!
# Restricting ordered derivatives and spatial curl errors

All words are ordered and act by scalar differentiation on matrix
entries. A time derivative of an error uses the temporal part of
the secondary estimate. A spatial derivative uses its spatial part.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Connection (Mat)
open Harmonic (X)
open Temporal (Model)
open Curvature.Terminal

namespace UnitSlab

variable (R : UnitSlab true) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : ι → R.M → Mat) (V : κ → R.M → Mat)

theorem subarray (e : ι → κ) (hi : Function.Injective e)
    (he : ∀ i, U i = V (e i)) (p : R.M) :
    R.arrayLength U p ≤ R.arrayLength V p := by
  classical
  let f (k : κ) := ∑ i, ∑ j, V k p i j ^ 2
  have hh : (∑ i, ∑ j, ∑ k, U i p j k ^ 2) = ∑ m ∈ Finset.univ.image e, f m := by
    rw [Finset.sum_image hi.injOn]
    simp only [he,f]
  unfold arrayLength
  rw [hh]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun _ _ _ => by unfold f; positivity)

theorem subarray_size (e : ι → κ) (hi : Function.Injective e)
    (he : ∀ i, U i = V (e i)) (t : R.J) (q : ℝ≥0∞) :
    R.arraySize U t q ≤ R.arraySize V t q := by
  apply eLpNorm_mono
  intro x
  rw [Function.comp_apply,Real.norm_of_nonneg
    (show 0 ≤ R.arrayLength U _ from Real.sqrt_nonneg _)]
  exact (R.subarray U V e hi he x.val).trans (Real.le_norm_self _)

theorem continuous_array (hu : ∀ i j k, Continuous (fun x => U i x j k)) :
    Continuous (R.arrayLength U) :=
  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => (hu i j k).pow 2).sqrt

theorem errorDerivative_le (t : R.J) {p : ℕ} (l : Word p) (β : Slot) :
    R.arraySize (Prefix.errorDerivative R l β) t 3 ≤
      R.arraySize (R.d (Orders.error R p)) t 3 +
        R.arraySize (R.dt (Orders.error R p)) t 3 := by
  cases β using Fin.cases with
  | zero =>
    exact le_add_left (R.subarray_size (Prefix.errorDerivative R l 0) (R.dt (Orders.error R p)) (fun k : Spatial => (l,k))
      (fun _ _ h => congrArg Prod.snd h) (fun _ => rfl) t 3)
  | succ i =>
    exact le_add_right (R.subarray_size (Prefix.errorDerivative R l i.succ) (R.d (Orders.error R p)) (fun k : Spatial => (i,l,k))
      (fun _ _ h => congrArg (fun z => z.2.2) h) (fun _ => rfl) t 3)

end UnitSlab

namespace Family.Base

universe u v w z a b
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
    (I : Base W F A) (B : Terminal.Bounds.{a,b,z,z,v,w} A.normalized)
    (p : ℕ) (t : I.cap.R.J)

theorem ordered_size :
    I.cap.R.arraySize (Orders.ordered I.cap.R p I.cap.R.C.A) t 6 ≤
      ENNReal.ofReal (B.C p) * I.budget p := by
  refine le_trans ?_ ((B.primary I.joinedPair p).trans
    (mul_le_mul_right (I.majorant_le_budget p) _))
  apply le_add_right
  unfold Orders.primary
  exact le_iSup_of_le t (le_add_right (le_add_right le_rfl))

theorem time_ordered_size :
    I.cap.R.arraySize (Orders.ordered I.cap.R p (I.cap.R.dt I.cap.R.C.spatialA)) t 6 ≤
      ENNReal.ofReal (B.C (p+1)) * I.budget (p+1) := by
  refine le_trans ?_ ((B.secondary I.joinedPair (p+1) (by omega)).trans
    (mul_le_mul_right (I.majorant_le_budget (p+1)) _))
  unfold Orders.secondary
  exact le_iSup_of_le t (le_add_left le_rfl)

theorem error_size (hp : 1 ≤ p) (l : Word p) (β : Slot) :
    I.cap.R.arraySize (Prefix.errorDerivative I.cap.R l β) t 3 ≤
      ENNReal.ofReal (B.C p) * I.budget p := by
  refine (I.cap.R.errorDerivative_le t l β).trans (le_trans ?_
    ((B.secondary I.joinedPair p hp).trans (mul_le_mul_right (I.majorant_le_budget p) _)))
  unfold Orders.secondary
  exact le_iSup_of_le t (le_add_right (le_add_right le_rfl))

theorem ordered_cylinder : I.cylinderSize (Orders.ordered I.cap.R p I.cap.R.C.A) 6 ≤
    ENNReal.ofReal (B.C p) * I.budget p :=
  I.cylinder_le _ _ (I.ordered_size B p)

theorem time_ordered_cylinder :
    I.cylinderSize (Orders.ordered I.cap.R p (I.cap.R.dt I.cap.R.C.spatialA)) 6 ≤
      ENNReal.ofReal (B.C (p+1)) * I.budget (p+1) :=
  I.cylinder_le _ _ (I.time_ordered_size B p)

theorem error_cylinder (hp : 1 ≤ p) (l : Word p) (β : Slot) :
    I.cylinderSize (Prefix.errorDerivative I.cap.R l β) 3 ≤
      ENNReal.ofReal (B.C p) * I.budget p :=
  I.cylinder_le _ _ fun t => I.error_size B p t hp l β

end Family.Base
end Curvature.Registration
