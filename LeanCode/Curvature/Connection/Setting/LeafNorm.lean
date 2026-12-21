import Curvature.Connection.Setting.Traces
import Curvature.Geometry.TimeCut.Transport

/-!
# Pointwise norms and derivatives on the leaf

Definition 37.1 (`st:connection:setting`). Both ordered index sums use
the actual induced metric. Restriction leaves the value coordinates
of a tensor-valued form fixed.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

open Tensor
namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)
variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

def leafAccelerationForm (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M)
    (p : N) : Dual ℝ (TangentSpace J p) :=
  ((g (j p) (C.acceleration (j p))).comp (mfderiv J I j p)).toLinearMap

include L in
theorem leafAccelerationForm_entry (i : Fin 3) (p : N) :
    C.leafAccelerationForm J j p (C.leafE J j i p) = C.a i (j p) := by
  change g (j p) (C.acceleration (j p)) (mfderiv J I j p (C.leafE J j i p)) = _
  rw [C.push_leafE L]
  rfl

theorem normSqA_eq (p : N) :
    C.normSqA (j p) = (C.spatial L).tensorNorm
      (External.one J (C.leafAccelerationForm J j) p) ^ 2 := by
  let V := External.one J (C.leafAccelerationForm J j) p
  let b := C.leafFrame L p
  have hb (i k) : (C.spatial L).flat p (b i) (b k) = if i = k then 1 else 0 :=
    C.leafFrame_orthonormal L p i k
  have hnn : 0 ≤ metricPair ((C.spatial L).flat p) 0 1 V V := by
    rw [metricPair_ortho hb]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  change _ = (Real.sqrt (metricPair _ _ _ V V)) ^ 2
  rw [Real.sq_sqrt hnn, metricPair_ortho hb, Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0, DivCurl.sum_tuples_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_subsingleton _ Fin.elim0, oneForm_component, Fin.cons_zero]
  dsimp only [V,b,External.one]
  rw [LinearEquiv.apply_symm_apply, C.leafFrame_apply L, C.leafAccelerationForm_entry L, sq]

include L in
theorem regular_leafK {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ Harmonic.X) :
    Coarea.RegularTensor J b ∞ (External.two J (fun q => (C.leafK J j q).toBilinForm)) := by
  refine External.regular_two (C.spatial L).toSmoothMetric (C.leafE J j)
    (fun _ => 1) (C.smooth_leafE L) (C.leaf_decompose L) b _ fun i k => ?_
  have h (q : N) : C.leafK J j q (C.leafE J j i q) (C.leafE J j k q) = C.k i k (j q) := by
    rw [C.leafK_apply L, C.push_leafE L, C.push_leafE L]
    rfl
  simp only [ContinuousLinearMap.toBilinForm_apply, h]
  exact (C.smooth_k i k).comp L.extension

theorem divK_entry (p : N) (l : Fin 3) :
    C.divK L p (C.leafE J j l p) =
      ∑ i, (D J (C.leafE J j i) (fun q => C.k i l (j q)) p -
        C.leafK J j p ((C.spatial L).vectorDerivative (C.leafE J j i) p
          (C.leafE J j i p)) (C.leafE J j l p) -
        C.leafK J j p (C.leafE J j i p) ((C.spatial L).vectorDerivative
          (C.leafE J j l) p (C.leafE J j i p))) := by
  have H := C.regular_leafK L (finBasis ℝ Harmonic.X)
  have he (q : N) (u v : TangentSpace J q) :
      oneFormEquiv _ (Tensor.insert 0 u (External.two J (fun z => (C.leafK J j z).toBilinForm) q)) v = C.leafK J j q u v :=
    letI := tangent_finite J q
    External.insert_bilinear _ u v
  have hs (q : N) (i : Fin 3) :
      C.leafK J j q (C.leafE J j i q) (C.leafE J j l q) = C.k i l (j q) := by
    rw [C.leafK_apply L, C.push_leafE L, C.push_leafE L]
    rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := External.two_deriv L.atlas (C.spatial L).toSmoothMetric
    (Cap.chosen L.atlas (C.spatial L).toSmoothMetric H p)
      (C.leafE J j i) (C.smooth_leafE L i) (C.smooth_leafE L l)
  simp only [he, hs] at h
  exact h

end Setting
end Curvature.Connection
