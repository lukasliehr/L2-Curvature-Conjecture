import Curvature.LeafHessian.Frame
import Curvature.Strategy.Framed.Estimates.Calculus

/-!
# The spatial frame of the data on a leaf

For `st:fd154-3:spatial-lapse-source`. The spatial vectors of the adapted frame restrict to a
smooth orthonormal frame of every leaf. Its rotation entries are the spatial block of the
connection, so its frame derivatives, commutators and Laplacian are the ones of the slab arrays.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Framed

open AngularGeometry.NormalSlab (slice_deriv)
open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (along second)
open Temporal.Interior (chartD_apply representative)

local notation "S" => 𝓘(ℝ,X)

variable {s : ℝ} (B : Framed s) {z : ChartPoint} {t : ℝ} {f : ChartPoint → ℝ} (ht : t ∈ Icc 0 s)

theorem frame_slice_smooth (i : Fin 3) (ht : t ∈ Icc 0 s) :
    ContDiff ℝ ∞ fun x : X => (B.e i.succ (t,x)).2 :=
  contDiffOn_univ.mp ((B.e_smooth i.succ).snd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ _ => ⟨ht,mem_univ _⟩)

theorem frame_representative (i : Fin 3) (a p : X) : VectorRepresentative S
    (fun x => (B.frameAt ht x).val i) a p (fun x => (B.e i.succ (t,x)).2) univ := by
  refine ⟨isOpen_univ,mem_univ _,(B.frame_slice_smooth i ht).contDiffOn,fun y hy => ?_⟩
  obtain ⟨q,hq,rfl⟩ := (extChartAt S a).surjOn hy.1
  rw [vectorEntry_apply hq,chartD_apply]
  exact (B.frameAt_apply ht q i).symm

/-- The spatial frame as a smooth orthonormal frame of the leaf at time t. -/
def leafBasis : LeafInverse.Frame (B.leafMetric t) where
  e x := (B.frameAt ht x).val
  ortho x := (B.frameAt ht x).property
  smooth i p a _ := ⟨_,_,B.frame_representative ht i a p⟩

theorem leafBasis_apply (x : X) (i : Fin 3) : (B.leafBasis ht).e x i = (B.e i.succ (t,x)).2 :=
  B.frameAt_apply ht x i

/-- The frame derivatives of a slab function on a leaf. -/
theorem leafBasis_along (hf : ContDiffOn ℝ ∞ f (slab s)) (i : Fin 3) :
    along (B.leafBasis ht) i (fun x => f (t,x)) = fun x => B.ds f i (t,x) := by
  funext x
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  have hd := slice_deriv (J := B.times) (E := X) (z := (t,x)) ht
    (hf.differentiableOn (by simp) _ hz)
  have h₂ : mfderiv S 𝓘(ℝ) (fun y : X => f (t,y)) x = fderiv ℝ (fun y : X => f (t,y)) x :=
    mfderiv_eq_fderiv
  refine (DFunLike.congr_fun h₂ _).trans ?_
  rw [hd.fderiv]
  exact congrArg (fderivWithin ℝ f (slab s) (t,x)) (B.product_time ht x i)

/-- The ordered second derivatives of a slab function on a leaf. -/
theorem leafBasis_second (hf : ContDiffOn ℝ ∞ f (slab s)) (x : X) :
    second (B.leafBasis ht) (fun x => f (t,x)) x =
      arrayNorm fun p : Fin 3 × Fin 3 => B.ds (B.ds f p.2) p.1 (t,x) := by
  rw [LeafHessian.second_eq,arrayNorm,Fintype.sum_prod_type]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· ^ 2) ?_)
  rw [B.leafBasis_along ht hf j]
  exact congrFun (B.leafBasis_along ht (B.ds_smooth hf j) i) x

/-- The rotation entries of the frame are the spatial block of the connection. -/
theorem leafBasis_rotation (l m i : Fin 3) (x : X) :
    (B.leafBasis ht).rotation (B.leaf_riemannian ht) l m i x = B.A l.succ (t,x) m.succ i.succ := by
  have hz : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩
  let hg := B.leaf_riemannian ht
  have h := hg.toSmoothMetric.vectorDerivative_eval (chartExtensions_of_smooth contMDiff_id)
    ((B.leafBasis ht).smooth i) (representative (B.leaf_metric_on ht) x)
      (B.frame_representative ht i x x) ((B.leafBasis ht).e x l)
  rw [chartD_apply,chartD_apply] at h
  have hd : fderiv ℝ (fun x : X => (B.e i.succ (t,x)).2) x (B.e l.succ (t,x)).2 =
      (fderivWithin ℝ (B.e i.succ) (slab s) (t,x) (B.e l.succ (t,x))).2 := by
    have h₁ := slice_deriv (J := B.times) (E := X) (z := (t,x)) ht
      ((B.e_smooth i.succ).differentiableOn (by simp) _ hz)
    rw [h₁.snd.fderiv]
    refine congrArg (fun v => (fderivWithin ℝ (B.e i.succ) (slab s) (t,x) v).2) ?_
    exact (B.e_succ hz l).symm
  have h₂ : hg.vectorDerivative (fun x => (B.leafBasis ht).e x i) x ((B.leafBasis ht).e x l) =
      ∑ a : Fin 3, B.A l.succ (t,x) a.succ i.succ • (B.leafBasis ht).e x a := by
    refine h.trans ?_
    rw [B.leafBasis_apply ht x l]
    refine (congrArg₂ (· + ·) hd rfl).trans ((B.leaf_frame hz l i).trans ?_)
    exact Finset.sum_congr rfl fun a _ => congrArg _ (B.leafBasis_apply ht x a).symm
  rw [LeafInverse.Frame.rotation,h₂,map_sum,sum_apply]
  have ho (a : Fin 3) : B.leafMetric t x ((B.leafBasis ht).e x a) ((B.leafBasis ht).e x m) =
      if a = m then 1 else 0 := (B.leafBasis ht).ortho x a m
  simp only [map_smul,smul_apply,smul_eq_mul,ho,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq']

/-- The rotation entries `(A_l)^m_i` as an array. -/
def rotationArray (p : Fin 3 × Fin 3 × Fin 3) (z : ChartPoint) : ℝ :=
  B.A p.1.succ z p.2.1.succ p.2.2.succ

theorem rotationArray_smooth (p : Fin 3 × Fin 3 × Fin 3) :
    ContDiffOn ℝ ∞ (B.rotationArray p) (slab s) := B.A_smooth _ _ _

theorem rotationArray_len (hz : z ∈ slab s) : len B.rotationArray z ≤ √2 * len B.pairs z := by
  rw [← B.spatial_len hz]
  refine arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 =>
    ((p.1,p.2.1.succ,p.2.2.succ) : Fin 3 × Fin 4 × Fin 4)) (fun p q h => ?_) fun a => B.spatial a z
  simp only [Prod.mk.injEq,Fin.succ_inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem d_rotationArray_len (hz : z ∈ slab s) :
    len (B.d B.rotationArray) z ≤ √2 * len (B.d B.pairs) z := by
  rw [← B.d_spatial_len hz]
  refine arrayNorm_injective (φ := fun p : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
    ((p.1,p.2.1,p.2.2.1.succ,p.2.2.2.succ) : Fin 3 × Fin 3 × Fin 4 × Fin 4)) (fun p q h => ?_)
      fun a => B.d B.spatial a z
  simp only [Prod.mk.injEq,Fin.succ_inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))

theorem leafBasis_rotationSize (x : X) :
    (B.leafBasis ht).rotationSize (B.leaf_riemannian ht) x = len B.rotationArray (t,x) := by
  rw [LeafInverse.Frame.rotationSize,len,arrayNorm]
  simp only [Fintype.sum_prod_type]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (B.leafBasis_rotation ht l m i x))

/-- The trace `∑ (A_l)^l_i` of the rotation entries. -/
def rotationTrace (i : Fin 3) (z : ChartPoint) : ℝ := ∑ l : Fin 3, B.A l.succ z l.succ i.succ

theorem rotationTrace_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (B.rotationTrace i) (slab s) :=
  .sum fun _ _ => B.A_smooth _ _ _

/-- The Laplacian of a slab function on a leaf in the frame. -/
theorem laplacian_ds (hf : ContDiffOn ℝ ∞ f (slab s)) (x : X) :
    laplacian (B.leaf_riemannian ht) (fun x => f (t,x)) x =
      ∑ i : Fin 3, (B.ds (B.ds f i) i (t,x) + B.rotationTrace i (t,x) * B.ds f i (t,x)) := by
  rw [LeafHessian.laplacian_frame (B.leafBasis ht) (B.leaf_riemannian ht)
    (contMDiff_iff_contDiff.mpr (slice_smooth hf ht))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : (B.leafBasis ht).trace (B.leaf_riemannian ht) i x = B.rotationTrace i (t,x) :=
    ((B.leafBasis ht).trace_eq _ i x).trans
      (Finset.sum_congr rfl fun l _ => B.leafBasis_rotation ht l l i x)
  rw [h₁,B.leafBasis_along ht hf i,B.leafBasis_along ht (B.ds_smooth hf i) i]

/-- The commutator coefficient `(A_l)^m_i - (A_i)^m_l`. -/
def bracket₃ (l i m : Fin 3) (z : ChartPoint) : ℝ :=
  B.A l.succ z m.succ i.succ - B.A i.succ z m.succ l.succ

theorem bracket₃_smooth (l i m : Fin 3) : ContDiffOn ℝ ∞ (B.bracket₃ l i m) (slab s) :=
  (B.A_smooth _ _ _).sub (B.A_smooth _ _ _)

/-- The commutator of two spatial frame derivatives. -/
theorem commutator_ds (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s) (l i : Fin 3) :
    B.ds (B.ds f i) l z = B.ds (B.ds f l) i z + ∑ m : Fin 3, B.bracket₃ l i m z * B.ds f m z := by
  have h := B.hess_symm hf hz l i
  rw [B.hess_entry hf hz,B.hess_entry hf hz] at h
  simp only [bracket₃,sub_mul,Finset.sum_sub_distrib]
  linarith only [h]

end Curvature.Optical.Lapse.Framed
