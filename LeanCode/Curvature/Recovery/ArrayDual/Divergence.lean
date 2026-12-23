import Curvature.LeafHessian.Poisson
import Curvature.ProductSlab.Sources.Entries
import Curvature.Recovery.ArrayDual.Sizes
import Curvature.Strategy.Framed.Estimates.LeafFrame
import Mathlib.Algebra.Order.Chebyshev

/-!
# The leaf divergence on a product

For `st:fd171-2:dual`. The leaf divergence of a tangent field on `[0,s] × ℝ³` is the trace of its
covariant derivative along the leaf and agrees with the intrinsic divergence of every leaf. For the
components `q_i` in the adapted frame it is `∑ (e_i q_i + q_i div e_i)`, where
`div e_i = ∑_j (A_j)^j_i` has modulus at most `√3 |A|`. Tests are integrated by parts on each leaf.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open AngularGeometry.NormalSlab (slice_deriv)
open Bel (ChartPoint ChartSpace)
open Chart (traceL christoffel)
open Connection (sign)
open Framed (len)
open Harmonic (volumeMeasure)
open Restart.Completed (length)
open Sobolev.Homogeneous (Test)
open Temporal.Interior (chartD_apply representative)

local notation "E" => Harmonic.X
local notation "S" => 𝓘(ℝ,Harmonic.X)

variable {Λ s t : ℝ} {Y : ChartPoint → ChartSpace} {z : ChartPoint}

namespace Fields

variable (B : Fields s)

/-- The leaf divergence of a tangent field, the trace of its covariant derivative on the leaf. -/
def leafDivergence (Y : ChartPoint → ChartSpace) (z : ChartPoint) : ℝ :=
  traceL (fderiv ℝ (fun x => Y (z.1,x)) z.2 + christoffel (fun x => B.g (z.1,x)) z.2 (Y z))

/-- The length of a leaf tangent field. -/
def tangentLength (Y : ChartPoint → ChartSpace) (z : ChartPoint) : ℝ := √(B.g z (Y z) (Y z))

variable {B}

theorem field_slice (hY : ContDiffOn ℝ ∞ Y (slab s)) (ht : t ∈ Icc 0 s) :
    ContDiff ℝ ∞ fun x : E => Y (t,x) :=
  contDiffOn_univ.mp (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ _ => ⟨ht,mem_univ _⟩)

theorem field_representative (hY : ContDiffOn ℝ ∞ Y (slab s)) (ht : t ∈ Icc 0 s) (a p : E) :
    VectorRepresentative S (fun x : E => Y (t,x)) a p (fun x => Y (t,x)) univ := by
  refine ⟨isOpen_univ,mem_univ _,(field_slice hY ht).contDiffOn,fun y hy => ?_⟩
  obtain ⟨q,hq,rfl⟩ := (extChartAt S a).surjOn hy.1
  rw [vectorEntry_apply hq,chartD_apply]
  rfl

variable (H : B.MetricFamily)
include H

/-- The leaf divergence is the divergence of the leaf metric. -/
theorem MetricFamily.leafDivergence_eq (hY : ContDiffOn ℝ ∞ Y (slab s)) (ht : t ∈ Icc 0 s) (x : E) :
    B.leafDivergence Y (t,x) = (H.riemannian ht).divergence (fun x : E => Y (t,x)) x := by
  have hG : Chart.IsMetricOn (fun x : E => B.g (t,x)) univ := H.leaf_metricOn ht
  have h (w : E) : (H.riemannian ht).vectorDerivative (fun x : E => Y (t,x)) x w =
      (fderiv ℝ (fun x : E => Y (t,x)) x + christoffel (fun x => B.g (t,x)) x (Y (t,x))) w := by
    have h := (H.riemannian ht).toSmoothMetric.vectorDerivative_eval
      (chartExtensions_of_smooth contMDiff_id) (X := fun x : E => Y (t,x))
      (fun p a _ => ⟨_,_,field_representative hY ht a p⟩) (representative hG x)
      (field_representative hY ht x x) w
    rw [chartD_apply,chartD_apply] at h
    refine h.trans (congrArg (fderiv ℝ (fun x : E => Y (t,x)) x w + ·) ?_)
    exact hG.christoffel_symm (mem_univ x) _ _
  exact (congrArg (LinearMap.trace ℝ E) (LinearMap.ext h)).symm

theorem MetricFamily.leaf_volumeMeasure (ht : t ∈ Icc 0 s) :
    B.leaf t = volumeMeasure (H.riemannian ht) := by
  refine Eq.trans ?_ (CoordinateDensity.volume_eq (d := 3) (H.riemannian ht)).symm
  rw [Fields.leaf]
  congr 1

/-- Integration by parts for real tests. -/
theorem MetricFamily.leaf_parts (hY : ContDiffOn ℝ ∞ Y (slab s)) (ht : t ∈ Icc 0 s) (φ : Test ℝ) :
    ∫ x, B.leafDivergence Y (t,x) * φ x ∂B.leaf t = -∫ x, fderiv ℝ φ x (Y (t,x)) ∂B.leaf t := by
  have hs := LeafInverse.smoothField_section (M := E) (V := fun x : E => Y (t,x))
    fun p a _ => ⟨_,_,field_representative hY ht a p⟩
  have h := (LeafHessian.compact_green (H.riemannian ht) hs
    (contMDiff_iff_contDiff.mpr φ.contDiff) φ.hasCompactSupport).2.2
  rw [H.leaf_volumeMeasure ht]
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (h.trans (congrArg (-·)
    (integral_congr_ae (.of_forall fun x => ?_))))
  · change B.leafDivergence Y (t,x) * φ x = φ x * _
    rw [H.leafDivergence_eq hY ht,mul_comm]
  · exact DFunLike.congr_fun mfderiv_eq_fderiv (Y (t,x))

end Fields

namespace Framed

variable (B : Framed s)

/-- The divergence of a frame vector is at most `√3 |A|`. -/
theorem rotationTrace_le (hz : z ∈ slab s) (i : Fin 3) :
    |B.rotationTrace i z| ≤ √3 * len B.pairs z := by
  have h₁ : B.rotationTrace i z ^ 2 ≤ 3 * len B.pairs z ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
      (f := fun l => B.A l.succ z l.succ i.succ)
    rw [Finset.card_univ,Fintype.card_fin] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [len,DivCurl.arrayNorm_sq,Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [B.entry_sign,Connection.sign_succ,one_mul,← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) ((B.skew_spatial l).entry_le hz _ _) 2).trans_eq ?_
    exact DivCurl.arrayNorm_sq _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Framed.len_nonneg _ _))
  rwa [mul_pow,Real.sq_sqrt (by norm_num)]

/-- The divergence of a field in the adapted frame. -/
theorem leafDivergence_frame {q : Fin 3 → ChartPoint → ℝ}
    (hq : ∀ i, ContDiffOn ℝ ∞ (q i) (slab s)) (hz : z ∈ slab s) :
    B.leafDivergence (fun y => ∑ i, q i y • (B.e i.succ y).2) z =
      ∑ i, (B.ds (q i) i z + q i z * B.rotationTrace i z) := by
  obtain ⟨t,x⟩ := z
  have ht : t ∈ Icc 0 s := hz.1
  have hY : ContDiffOn ℝ ∞ (fun y => ∑ i, q i y • (B.e i.succ y).2) (slab s) :=
    .sum fun i _ => (hq i).smul (B.e_smooth i.succ).snd
  have h := LeafInverse.divergence_frame (B.leafBasis ht) (B.leaf_riemannian ht)
    (B := fun x : E => WithLp.toLp 2 fun i => q i (t,x))
    (fun i => contMDiff_iff_contDiff.mpr (slice_smooth (hq i) ht)) x
  refine (B.metricFamily.leafDivergence_eq hY ht x).trans (Eq.trans ?_ (h.trans ?_))
  · refine congrArg (fun V : E → E => (B.leaf_riemannian ht).divergence V x) (funext fun x => ?_)
    exact Finset.sum_congr rfl fun i _ => congrArg (q i (t,x) • ·) (B.leafBasis_apply ht x i).symm
  · rw [LeafInverse.frameDivergence,LeafInverse.traceTerm,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) ?_ ?_
    · exact congrFun (B.leafBasis_along ht (hq i) i) x
    · rw [mul_comm]
      refine congrArg (q i (t,x) * ·) (((B.leafBasis ht).trace_eq _ i x).trans ?_)
      exact Finset.sum_congr rfl fun l _ => B.leafBasis_rotation ht l l i x

/-- `div (G e_i) = e_iG + G div e_i`. -/
theorem leafDivergence_single {G : ChartPoint → ℝ} (hG : ContDiffOn ℝ ∞ G (slab s))
    (hz : z ∈ slab s) (i : Fin 3) : B.leafDivergence (fun y => G y • (B.e i.succ y).2) z =
      B.ds G i z + G z * B.rotationTrace i z := by
  let q : Fin 3 → ChartPoint → ℝ := fun j y => if j = i then G y else 0
  have hq (j : Fin 3) : ContDiffOn ℝ ∞ (q j) (slab s) := by
    by_cases h : j = i
    · simpa only [q,if_pos h] using hG
    · simpa only [q,if_neg h] using contDiffOn_const
  have h := B.leafDivergence_frame hq hz
  have he : (fun y => ∑ j, q j y • (B.e j.succ y).2) = fun y => G y • (B.e i.succ y).2 := by
    funext y
    simp only [q,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [he] at h
  rw [h,Finset.sum_eq_single i (fun j _ hj => ?_) fun h => (h (Finset.mem_univ i)).elim]
  · simp only [q,if_true]
  · simp only [q,if_neg hj,zero_mul,add_zero]
    change fderivWithin ℝ (fun _ => (0:ℝ)) (slab s) z _ = 0
    rw [fderivWithin_const_apply]
    rfl

end Framed

end Curvature.Optical.Lapse
