import Curvature.Optical.Lapse.Leaf.Commutator
import Curvature.Optical.Lapse.Leaf.Lengths

/-!
# Lengths of leaf derivatives in the adapted frame

For `st:fd109-1:lapse-spatial` and `st:fd109-1:lapse-mixed`. The lengths of the differential, the
Hessian and its covariant derivative of a slab function on a leaf are the array norms of their
entries. The arrays `a`, `da`, `dda` and `dr` are subarrays of `A_0`, `dA_0`, `ddA_0` and `dA`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Framed (ds len len_nonneg)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq arrayNorm_add arrayNorm_reindex
  arrayNorm_product arrayNorm_contract threeNorm)

section Arrays
variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]

/-- The contraction of an array with a vector. -/
theorem arrayNorm_vector (P : I × A → ℝ) (v : A → ℝ) :
    arrayNorm (fun i => ∑ a, P (i,a) * v a) ≤ arrayNorm P * arrayNorm v := by
  have h := arrayNorm_contract (J := Unit) P fun p => v p.1
  have h₁ : arrayNorm (fun u : I × Unit => ∑ a, P (u.1,a) * v a) =
      arrayNorm (fun i => ∑ a, P (i,a) * v a) :=
    arrayNorm_reindex (Equiv.prodPUnit I) fun i => ∑ a, P (i,a) * v a
  have h₂ : arrayNorm (fun p : A × Unit => v p.1) = arrayNorm v :=
    arrayNorm_reindex (Equiv.prodPUnit A) v
  rwa [h₁,h₂] at h

theorem arrayNorm_sum (P Q : I → ℝ) :
    arrayNorm (fun i => P i + Q i) ≤ arrayNorm P + arrayNorm Q := arrayNorm_add P Q

theorem arrayNorm_smul (c : ℝ) (P : I → ℝ) :
    arrayNorm (fun i => c * P i) = |c| * arrayNorm P := by
  have h := arrayNorm_product (fun _ : Unit => c) P
  rw [DivCurl.arrayNorm_scalar] at h
  rw [← h]
  exact (arrayNorm_reindex (Equiv.punitProd I) fun i => c * P i).symm

end Arrays

namespace Data

open AngularGeometry (NormalSlab)
open AngularGeometry.NormalSlab (slice_deriv)
open Bel (ChartPoint)
open Green.LogLapse (P dK)
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)

variable {s Λ η : ℝ} (B : Data s Λ η) {z : ChartPoint} {t : ℝ} {f h : ChartPoint → ℝ}

section Rules

variable (hf : ContDiffOn ℝ ∞ f (slab s)) (hh : ContDiffOn ℝ ∞ h (slab s)) (hz : z ∈ slab s)
include hz

theorem ds_congr (he : EqOn f h (slab s)) (i : Fin 3) : B.ds f i z = B.ds h i z := by
  rw [ds,ds,fderivWithin_congr he (he hz)]

include hf hh

theorem ds_add (i : Fin 3) : B.ds (fun y => f y + h y) i z = B.ds f i z + B.ds h i z :=
  DFunLike.congr_fun ((((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).add
    (hh.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (B.unique z hz)) _

theorem ds_sub (i : Fin 3) : B.ds (fun y => f y - h y) i z = B.ds f i z - B.ds h i z :=
  DFunLike.congr_fun ((((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).sub
    (hh.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (B.unique z hz)) _

theorem ds_mul (i : Fin 3) :
    B.ds (fun y => f y * h y) i z = B.ds f i z * h z + f z * B.ds h i z := by
  have h₁ := (((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).mul
    (hh.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (B.unique z hz)
  refine (DFunLike.congr_fun h₁ (B.e i.succ z)).trans ?_
  change f z * B.ds h i z + h z * B.ds f i z = _
  ring

end Rules

theorem ds_sum {ι : Type*} [Fintype ι] {F : ι → ChartPoint → ℝ}
    (hF : ∀ j, ContDiffOn ℝ ∞ (F j) (slab s)) (hz : z ∈ slab s) (i : Fin 3) :
    B.ds (fun y => ∑ j, F j y) i z = ∑ j, B.ds (F j) i z := by
  have h := (HasFDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    ((hF j).differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (B.unique z hz)
  refine (DFunLike.congr_fun h (B.e i.succ z)).trans ?_
  rw [sum_apply]
  rfl

section Lengths
variable (hf : ContDiffOn ℝ ∞ f (slab s)) (ht : t ∈ Icc 0 s) (x : X)
include hf

/-- The length of the differential on a leaf. -/
theorem differential_len : (B.leaf_riemannian ht).differentialNorm (fun y => f (t,y)) x =
    len (B.ds f) (t,x) := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  have hd := slice_deriv (J := B.times) (E := X) (z := (t,x)) ht
    (hf.differentiableOn (by simp) _ hz)
  have h₀ := (B.leaf_riemannian ht).differentialNorm_nonneg (fun y => f (t,y)) x
  have h₁ := DivCurl.differentialNorm_sq (B.leaf_riemannian ht) (fun y => f (t,y)) (B.frameAt ht x)
  rw [← Real.sqrt_sq h₀,h₁,len,arrayNorm]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_)
  have h₂ : mfderiv S 𝓘(ℝ) (fun y : X => f (t,y)) x = fderiv ℝ (fun y : X => f (t,y)) x :=
    mfderiv_eq_fderiv
  refine (DFunLike.congr_fun h₂ _).trans ?_
  rw [hd.fderiv]
  exact congrArg (fderivWithin ℝ f (slab s) (t,x)) (B.product_time ht x i)

/-- The length of the leaf Hessian. -/
theorem hessian_len : P (B.leaf_riemannian ht) (fun y => f (t,y)) x =
    arrayNorm fun p : Fin 3 × Fin 3 => B.entry (B.hess f) p.1 p.2 (t,x) := by
  letI := tangent_finite S x
  have h := DivCurl.tensorNorm_block (L := (B.leaf_riemannian ht).flat x)
    (fun i j => (B.frameAt ht x).property i j) (Tensor.hessian Initial.basis
      (B.leaf_riemannian ht).toSmoothMetric (fun y => f (t,y)) x)
  refine h.trans ((DivCurl.blockNorm_eq _).trans (congrArg arrayNorm (funext fun p => ?_)))
  exact (B.hessian_entries hf ht x p.1 p.2).trans (B.hess_entry hf ⟨ht,mem_univ _⟩ p.1 p.2).symm

/-- The length of the covariant derivative of the leaf Hessian. -/
theorem third_len : dK (B.leaf_riemannian ht) (Tensor.hessian Initial.basis
      (B.leaf_riemannian ht).toSmoothMetric fun y => f (t,y)) x =
    arrayNorm fun p : Fin 3 × Fin 3 × Fin 3 =>
      B.dentry (B.entry (B.hess f)) p.1 p.2.1 p.2.2 (t,x) := by
  have h := DivCurl.tensorNorm_three (L := (B.leaf_riemannian ht).flat x)
    (fun i j => (B.frameAt ht x).property i j) (Tensor.covariantDerivative Initial.basis
      (B.leaf_riemannian ht).toSmoothMetric (Tensor.hessian Initial.basis
        (B.leaf_riemannian ht).toSmoothMetric fun y => f (t,y)) x)
  refine h.trans ?_
  rw [threeNorm,arrayNorm]
  simp only [Fintype.sum_prod_type]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_)
  exact B.hessian_derivative hf ht x l i j

end Lengths

/-- The length of `a = ∇log n`. -/
theorem log_len (ht : t ∈ Icc 0 s) (x : X) :
    (B.leaf_riemannian ht).differentialNorm (fun y => Real.log (B.n (t,y))) x =
      len B.aa (t,x) := by
  have hl : ContDiffOn ℝ ∞ (fun z => Real.log (B.n z)) (slab s) :=
    B.lapse_smooth.log fun z hz => (B.n_pos hz).ne'
  rw [B.differential_len hl ht x]
  exact congrArg arrayNorm (funext fun i => B.log_lapse ⟨ht,mem_univ _⟩ i)

/-- The factor `n ≤ 1` does not increase lengths. -/
theorem lapse_scale (hz : z ∈ slab s) {ι : Type*} [Fintype ι] (G : ι → ℝ) :
    arrayNorm (fun i => B.n z * G i) ≤ arrayNorm G := by
  rw [arrayNorm_smul,abs_of_pos (B.n_pos hz)]
  exact mul_le_of_le_one_left (arrayNorm_nonneg _) (B.lapse z hz).2

section Subarrays

theorem aa_len : len B.aa z ≤ len B.temporal z :=
  arrayNorm_injective (φ := fun i : Fin 3 => ((i.succ,0) : Fin 4 × Fin 4))
    (fun _ _ h => Fin.succ_injective _ (congrArg Prod.fst h)) fun a => B.temporal a z

theorem daa_len : arrayNorm (fun p : Fin 3 × Fin 3 => B.ds (B.aa p.2) p.1 z) ≤
    len (B.d B.temporal) z :=
  arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 => ((p.1,p.2.succ,0) : Fin 3 × Fin 4 × Fin 4))
    (fun p q h => by
      simp only [Prod.mk.injEq,Fin.succ_inj,and_true] at h
      exact Prod.ext h.1 h.2) fun a => B.d B.temporal a z

theorem ddaa_len :
    arrayNorm (fun p : Fin 3 × Fin 3 × Fin 3 => B.ds (B.ds (B.aa p.2.2) p.2.1) p.1 z) ≤
      len (B.d (B.d B.temporal)) z :=
  arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 =>
      ((p.1,p.2.1,p.2.2.succ,0) : Fin 3 × Fin 3 × Fin 4 × Fin 4))
    (fun p q h => by
      simp only [Prod.mk.injEq,Fin.succ_inj,and_true] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)) fun a => B.d (B.d B.temporal) a z

theorem drotation_len : arrayNorm (fun p : (Fin 3 × Fin 3 × Fin 3) × Fin 3 =>
    B.ds (fun y => B.A p.1.2.1.succ y p.2.succ p.1.2.2.succ) p.1.1 z) ≤ len (B.d B.spatial) z :=
  arrayNorm_injective (φ := fun p : (Fin 3 × Fin 3 × Fin 3) × Fin 3 =>
      ((p.1.1,p.1.2.1,p.2.succ,p.1.2.2.succ) : Fin 3 × Fin 3 × Fin 4 × Fin 4))
    (fun p q h => by
      simp only [Prod.mk.injEq,Fin.succ_inj] at h
      exact Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.2)) h.2.2.1) fun a => B.d B.spatial a z

end Subarrays

end Data
end Curvature.Optical.Lapse
