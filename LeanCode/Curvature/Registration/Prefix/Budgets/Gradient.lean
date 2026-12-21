import Curvature.Registration.Prefix.Budgets.Orders
import Curvature.Sobolev.Morrey
import Curvature.Sobolev.ThreeSmooth

/-!
# Cartesian and frame derivatives on the harmonic member

Use the inverse frame in the actual normal coordinates of the
comparison cylinder. Applying the scalar estimate to each component
and taking a single square sum keeps the constant independent of
the size of the array.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Connection (Mat)
open Sobolev (classicalGradient axis)
open Harmonic (X)
open Temporal (Model)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

namespace UnitSlab

variable (R : UnitSlab true) (t : R.J) (f : R.M → ℝ)

def leafFunction (x : X) := f (R.Y (t.val,x))

theorem leafFunction_smooth (hf : SmoothScalar A f) :
    ContDiff ℝ ∞ (R.leafFunction t f) :=
  contMDiff_iff_contDiff.mp ((Coarea.scalar_contMDiff hf).comp
    ((R.cartan.level t).smooth.comp (R.label t).contMDiff))

theorem leafFunction_deriv (hf : SmoothScalar A f) (x v : X) :
    fderiv ℝ (R.leafFunction t f) x v =
      mvfderiv A f (R.Y (t.val,x)) (R.frame t.val x (0,v)) := by
  let L := R.j t
  have hj : MDifferentiable S A L := (R.cartan.level t).smooth.mdifferentiable (by simp)
  have he := (R.label t).contMDiff.mdifferentiable (by simp)
  have hh := mfderiv_comp_apply x (hf.mdifferentiable ((L ∘ R.label t) x)) ((hj.comp he) x) v
  rw [mfderiv_comp_apply x (hj (R.label t x)) (he x),mfderiv_eq_fderiv] at hh
  rw [R.frame_spatial]
  exact hh

variable {ι : Type*} [Fintype ι] (U : ι → R.M → Mat)

abbrev ArrayIndex (ι : Type*) := ι × Slot × Slot

def leafArray (x : X) : EuclideanSpace ℝ (ArrayIndex ι) :=
  WithLp.toLp 2 fun i => U i.1 (R.Y (t.val,x)) i.2.1 i.2.2

theorem leafArray_smooth (hu : ∀ i j k, SmoothScalar A (fun p => U i p j k)) :
    ContDiff ℝ ∞ (R.leafArray t U) :=
  (contDiff_piLp 2).mpr fun i => R.leafFunction_smooth t _ (hu i.1 i.2.1 i.2.2)

theorem leafArray_norm (x : X) :
    ‖R.leafArray t U x‖ = R.arrayLength U (R.Y (t.val,x)) := by
  rw [← Real.sqrt_sq (norm_nonneg (R.leafArray t U x)),EuclideanSpace.real_norm_sq_eq]
  simp only [ArrayIndex,Fintype.sum_prod_type,leafArray,WithLp.ofLp_toLp,arrayLength]

theorem leafArray_deriv (hu : ∀ i j k, SmoothScalar A (fun p => U i p j k))
    (x v : X) (i : ArrayIndex ι) :
    fderiv ℝ (R.leafArray t U) x v i =
      fderiv ℝ (R.leafFunction t (fun p => U i.1 p i.2.1 i.2.2)) x v := by
  let L : EuclideanSpace ℝ (ArrayIndex ι) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (DFunLike.congr_fun (L.hasFDerivAt.comp x
    ((R.leafArray_smooth t U hu).differentiable (by simp) x).hasFDerivAt).fderiv v).symm

end UnitSlab

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {B : SignedReference s cStar Cext M η}
    (I : Base W F B) (t : I.cap.R.J) {x : X}

theorem derivative_entry (f : I.cap.R.M → ℝ) (hf : SmoothScalar A f)
    (hx : x ∈ ball (0:X) F.R₂) (v : X) :
    fderiv ℝ (I.cap.R.leafFunction t f) x v =
      ∑ i, I.coord.rows (t.val,x) v i * I.cap.R.C.d f (I.cap.R.Y (t.val,x)) i := by
  let z := (t.val,x)
  have hz : z ∈ (I.G.capParameters I.size).K := ⟨t.property,hx⟩
  have he := I.coord.expand hz (v := (0,v)) rfl
  simp_rw [I.coord.rows_apply]
  rw [I.cap.R.leafFunction_deriv t f hf]
  have h := congrArg (fun w => mvfderiv A f (I.cap.R.Y z)
    (I.cap.R.frame z.1 z.2 w)) he
  simp only [map_sum,map_smul,smul_eq_mul] at h
  have hh (i : Slot) : I.cap.R.frame z.1 z.2 (I.coord.e i z) =
      I.cap.R.C.e i (I.cap.R.Y z) :=
    Family.frame_push I.cap.B I.G I.size ((I.G.capParameters I.size).subset hz) i
  simp_rw [hh] at h
  exact h.symm

theorem gradient_entry (f : I.cap.R.M → ℝ) (hf : SmoothScalar A f)
    (hx : x ∈ ball (0:X) F.R₂) :
    (∑ i, (fderiv ℝ (I.cap.R.leafFunction t f) x (axis i))^2) ≤
      F.Λ * ∑ i, (I.cap.R.C.d f (I.cap.R.Y (t.val,x)) i)^2 := by
  let D := fderiv ℝ (I.cap.R.leafFunction t f) x
  let g : X := WithLp.toLp 2 (fun i => D (axis i))
  let h : X := WithLp.toLp 2 (I.cap.R.C.d f (I.cap.R.Y (t.val,x)))
  let z := (t.val,x)
  have hz : z ∈ (I.G.capParameters I.size).K := ⟨t.property,hx⟩
  have he : ‖g‖^2 = D g := by
    conv_rhs => rw [← Sobolev.sum_coord_axis g]
    rw [EuclideanSpace.real_norm_sq_eq,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,sq]
  have hD : D g = ⟪I.coord.rows z g,h⟫ := by
    rw [I.derivative_entry t f hf hx,PiLp.inner_apply]
    simp only [Real.inner_apply,h,z]
  have hh : ‖g‖ ≤ √F.Λ * ‖h‖ := by
    by_cases h0 : g = 0
    · rw [h0,norm_zero]
      positivity
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h0)
    rw [← sq,he,hD,mul_left_comm]
    exact (real_inner_le_norm _ _).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((I.coord.rows z).le_of_opNorm_le (I.coord.frame_bounds hz).2 g) (norm_nonneg _))
  have hs := pow_le_pow_left₀ (norm_nonneg g) hh 2
  rw [mul_pow,Real.sq_sqrt F.Λ_pos.le,EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq] at hs
  exact hs

variable {ι : Type*} [Fintype ι] (U : ι → I.cap.R.M → Mat)

theorem gradient_bound (hu : ∀ i j k, SmoothScalar A (fun p => U i p j k))
    (hx : x ∈ ball (0:X) F.R₂) :
    ‖classicalGradient (I.cap.R.leafArray t U) x‖ ≤
      √F.Λ * I.labelLength (I.cap.R.d U) (t.val,x) := by
  have hh : 0 ≤ √F.Λ * I.labelLength (I.cap.R.d U) (t.val,x) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ hh
  rw [mul_pow,Real.sq_sqrt F.Λ_pos.le,Sobolev.gradient_norm_sq,
    labelLength,UnitSlab.arrayLength,Real.sq_sqrt (by positivity)]
  simp only [classicalGradient,WithLp.ofLp_toLp,EuclideanSpace.real_norm_sq_eq,
    I.cap.R.leafArray_deriv t U hu]
  rw [Finset.sum_comm]
  let g (i : UnitSlab.ArrayIndex ι) := fun p => U i.1 p i.2.1 i.2.2
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : UnitSlab.ArrayIndex ι) _ => I.gradient_entry t (g i) (hu _ _ _) hx)
  refine hh.trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [UnitSlab.ArrayIndex,Fintype.sum_prod_type]
  rfl

end Family.Base
end Curvature.Registration
