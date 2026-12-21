import Curvature.Registration.Prefix.Budgets.Orders

/-!
# Ordered derivatives in the supplied frame

The original smooth fields have joint chart germs at both caps.
Consequently the restriction of each ordered derivative is the
ordered directional derivative in the comparison cylinder. The
commutator and all error entries have smooth representatives.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Connection (Mat)
open Curvature.Terminal
open Temporal (Model)
local notation "A" => 𝓡∂ 4

namespace UnitSlab

variable (R : UnitSlab true) {ι : Type*}

def MatrixSmooth (U : ι → R.M → Mat) : Prop :=
  ∀ i j k, SmoothScalar A (fun p => U i p j k)

variable {R} {U : ι → R.M → Mat}

namespace MatrixSmooth

variable (hu : R.MatrixSmooth U)
include hu

theorem ordered (p : ℕ) : R.MatrixSmooth (Orders.ordered R p U) := by
  induction p with
  | zero =>
    rintro ⟨l,i⟩ j k
    exact hu i j k
  | succ p ih =>
    rintro ⟨l,i⟩ j k
    rw [Orders.ordered_succ]
    exact (ih (Fin.tail l,i) j k).directional (R.C.smooth (l 0).succ)

theorem spatial : R.MatrixSmooth (R.d U) := by
  rintro ⟨m,i⟩ j k
  exact (hu i j k).directional (R.C.smooth m.succ)

theorem temporal : R.MatrixSmooth (R.dt U) := by
  intro i j k
  exact (hu i j k).directional (R.C.smooth 0)

theorem cont [Fintype ι] : Continuous (R.arrayLength U) :=
  R.continuous_array U fun i j k => (hu i j k).mdifferentiable.continuous

end MatrixSmooth

variable (R)

theorem full_smooth : R.MatrixSmooth R.C.A := R.C.smooth_A

theorem spatial_smooth : R.MatrixSmooth R.C.spatialA :=
  fun i j k => R.C.smooth_A i.succ j k

theorem potential_smooth : R.MatrixSmooth R.potential.B := R.potential.smooth

theorem error_smooth (p : ℕ) : R.MatrixSmooth (Orders.error R p) := by
  rintro ⟨l,i⟩ j k
  simp only [Orders.error,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine ((R.spatial_smooth.ordered p) (l,i) j k).sub (SmoothScalar.sum _ fun m =>
    SmoothScalar.sum _ fun n => ?_)
  exact (SmoothScalar.constant (WeylArray.epsilon i m n)).mul
    ((R.potential_smooth.ordered p).spatial (m,l,n) j k)

theorem errorDerivative_smooth {p : ℕ} (l : Word p) (β : Slot) :
    R.MatrixSmooth (Prefix.errorDerivative R l β) :=
  fun k i j => (R.error_smooth p (l,k) i j).directional (R.C.smooth β)

theorem smooth_error : R.MatrixSmooth R.error := by
  intro i j k
  cases i using Fin.cases with
  | zero => exact R.C.smooth_A 0 j k
  | succ i => exact R.potential.smooth_error R.C i j k

theorem Z_smooth : R.MatrixSmooth R.Z := by
  rintro ⟨i,j⟩ k l
  simp only [Z,Connection.comm,Matrix.add_apply,Matrix.sub_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  have h (a b : Slot) : SmoothScalar A (fun x =>
      ∑ m, R.C.A a x k m * R.C.A b x m l) :=
    SmoothScalar.sum _ fun m => (R.C.smooth_A a k m).mul (R.C.smooth_A b m l)
  exact ((((R.smooth_error j k l).directional (R.C.smooth i)).sub
    ((R.smooth_error i k l).directional (R.C.smooth j))).sub
      (SmoothScalar.sum _ fun m => (R.C.smooth_structureCoeff i j m).mul
        (R.C.smooth_A m k l))).add ((h i j).sub (h j i))

end UnitSlab

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {B : SignedReference s cStar Cext M η}
    (I : Base W F B) {z : Model}

theorem coord_along {f : I.cap.R.M → ℝ} (hf : SmoothScalar A f)
    (hz : z ∈ (I.G.capParameters I.size).K) (β : Slot) :
    I.coord.along β (f ∘ I.cap.R.Y) z = Connection.D A (I.cap.R.C.e β) f (I.cap.R.Y z) := by
  let p := I.G.capParameters I.size
  have hd := ((I.cap.R.Y_smooth.mono p.subset) z hz).mdifferentiableWithinAt (by simp)
  have he := mfderiv_comp_mfderivWithin z (hf.mdifferentiable _) hd
    (p.unique z hz).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at he
  rw [SpatialCap.Cylinder.along]
  refine (DFunLike.congr_fun he (I.coord.e β z)).trans ?_
  change mvfderiv A f (I.cap.R.Y z) (mfderivWithin 𝓘(ℝ,Model) A I.cap.R.Y p.K z (I.coord.e β z)) = _
  rw [← I.cap.R.frame_eq_on p.unique p.subset hz]
  exact congrArg (mvfderiv A f (I.cap.R.Y z))
    (Family.frame_push I.cap.B I.G I.size (p.subset hz) β)

theorem coord_ordered {ι : Type*} {U : ι → I.cap.R.M → Mat}
    (hu : I.cap.R.MatrixSmooth U) (l : ι) (i j : Slot) (p : ℕ) (w : Word p)
    (hz : z ∈ (I.G.capParameters I.size).K) :
    I.coord.word p w (fun z => U l (I.cap.R.Y z) i j) z =
      Orders.ordered I.cap.R p U (w,l) (I.cap.R.Y z) i j := by
  induction p generalizing z with
  | zero => rfl
  | succ p ih =>
    let f := fun z => U l (I.cap.R.Y z) i j
    let g := fun x => Orders.ordered I.cap.R p U (Fin.tail w,l) x i j
    have he : EqOn (I.coord.word p (Fin.tail w) f) (g ∘ I.cap.R.Y)
        (I.G.capParameters I.size).K := fun _ h => ih (Fin.tail w) h
    rw [SpatialCap.Cylinder.word,SpatialCap.Cylinder.d,SpatialCap.Cylinder.along,
      fderivWithin_congr he (he hz),Orders.ordered_succ]
    exact I.coord_along (hu.ordered p (Fin.tail w,l) i j) hz (w 0).succ

end Family.Base
end Curvature.Registration
