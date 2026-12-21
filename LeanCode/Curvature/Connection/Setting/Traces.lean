import Curvature.Connection.Setting.Components
import Curvature.Connection.Setting.Projection
import Curvature.DivCurl.Notation.Components

/-!
# External traces and intrinsic divergence

Definition 37.1 (`st:connection:setting`). Real one-forms and bilinear
forms are actual elements of the cotangent and tensor spaces. Each
formula also applies to the entries of a matrix. The leaf divergence
differentiates the restriction and uses the Levi-Civita connection on
that same leaf.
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

local notation "B" => finBasis ℝ E

def divOne (η : ∀ p : M, Dual ℝ (TangentSpace I p)) (p : M) :=
  ∑ i : Fin 4, sign i * oneFormEquiv _
    (Cap.along C.atlas g B (C.e i) (External.one I η) p) (C.e i p)

def divTwo (W : ∀ p : M, LinearMap.BilinForm ℝ (TangentSpace I p)) (ν : Fin 4) (p : M) :=
  ∑ i : Fin 4, sign i * oneFormEquiv _ (Tensor.insert 0 (C.e i p)
    (Cap.along C.atlas g B (C.e i) (External.two I W) p)) (C.e ν p)

def boxOne (η : ∀ p : M, Dual ℝ (TangentSpace I p)) (p : M) (X : TangentSpace I p) :=
  let T := Cap.localDerivative C.atlas g B (Cap.localDerivative C.atlas g B (External.one I η))
  ∑ i : Fin 4, sign i * oneFormEquiv _
    (Tensor.insert 0 (C.e i p) (Tensor.insert 0 (C.e i p) (T p))) X

theorem divOne_eq (η : ∀ p : M, Dual ℝ (TangentSpace I p))
    (hη : ∀ i, SmoothScalar I (fun p => η p (C.e i p))) (p : M) :
    C.divOne η p = ∑ i : Fin 4, sign i * (D I (C.e i) (fun q => η q (C.e i q)) p -
      η p (C.metric.vectorDerivative (C.e i) p (C.e i p))) := by
  have H := External.regular_one C.metric.toSmoothMetric C.e sign C.smooth C.decompose B η hη
  refine Finset.sum_congr rfl fun i _ => congrArg (sign i * ·) ?_
  have h := External.one_deriv C.atlas C.metric.toSmoothMetric
    (Cap.chosen C.atlas C.metric.toSmoothMetric H p) (C.e i) (Y := C.e i) (C.smooth i)
  simpa only [External.one, LinearEquiv.apply_symm_apply] using h

theorem divTwo_eq (W : ∀ p : M, LinearMap.BilinForm ℝ (TangentSpace I p))
    (hW : ∀ i j, SmoothScalar I (fun p => W p (C.e i p) (C.e j p))) (ν : Fin 4) (p : M) :
    C.divTwo W ν p = ∑ i : Fin 4, sign i *
      (D I (C.e i) (fun q => W q (C.e i q) (C.e ν q)) p -
        W p (C.metric.vectorDerivative (C.e i) p (C.e i p)) (C.e ν p) -
        W p (C.e i p) (C.metric.vectorDerivative (C.e ν) p (C.e i p))) := by
  have H := External.regular_two C.metric.toSmoothMetric C.e sign C.smooth C.decompose B W hW
  have he (q : M) (u v : TangentSpace I q) :
      oneFormEquiv _ (Tensor.insert 0 u (External.two I W q)) v = W q u v :=
    letI := tangent_finite I q
    External.insert_bilinear (W q) u v
  refine Finset.sum_congr rfl fun i _ => congrArg (sign i * ·) ?_
  have h := External.two_deriv C.atlas C.metric.toSmoothMetric
    (Cap.chosen C.atlas C.metric.toSmoothMetric H p) (C.e i) (Y := C.e i) (Z := C.e ν)
    (C.smooth i) (C.smooth ν)
  simpa only [he] using h

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

include L in
theorem leaf_decompose (p : N) (v : TangentSpace J p) :
    v = ∑ i : Fin 3, (1 * inducedField J I j g p v (C.leafE J j i p)) • C.leafE J j i p := by
  have he (i : Fin 3) : inducedField J I j g p v (C.leafE J j i p) =
      (C.leafFrame L p).repr v i := by
    rw [← C.leafFrame_apply L]
    exact (C.leafFrame_orthonormal L p).coord v i
  simp_rw [one_mul, he, ← C.leafFrame_apply L]
  exact ((C.leafFrame L p).sum_repr v).symm

theorem normSqK_eq (p : N) :
    letI := tangent_finite J p
    C.normSqK (j p) = (C.spatial L).tensorNorm
      (ofBilinear (C.leafK J j p).toBilinForm) ^ 2 := by
  letI := tangent_finite J p
  let b := C.leafFrame L p
  have h := DivCurl.tensorNorm_block (b := b) (L := (C.spatial L).flat p)
    (fun i j => C.leafFrame_orthonormal L p i j) (ofBilinear (C.leafK J j p).toBilinForm)
  rw [IsRiemannian.tensorNorm, h, DivCurl.blockNorm_sq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [DivCurl.tensorBlock_ofBilinear, ContinuousLinearMap.toBilinForm_apply]
    exact congrArg (· ^ 2) (C.leafK_entry L p i k).symm

/-- Spatial restriction with one actual pullback in each tangent slot. -/
def restrictOne (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (η : ∀ q : M, TangentSpace I q →ₗ[ℝ] V) (p : N) :
    TangentSpace J p →ₗ[ℝ] V := (η (j p)).comp (mfderiv J I j p).toLinearMap

def leafDiv (η : ∀ p : N, Dual ℝ (TangentSpace J p)) (p : N) :=
  ∑ i, (D J (C.leafE J j i) (fun q => η q (C.leafE J j i q)) p -
    η p ((C.spatial L).vectorDerivative (C.leafE J j i) p (C.leafE J j i p)))

def restrictDiv (η : ∀ p : M, Dual ℝ (TangentSpace I p)) :=
  C.leafDiv L (restrictOne J j η)

/-- Use the metric duals of the spatial frame to reconstruct a one-form
with the prescribed triple of components. -/
def triple (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Fin 3 → N → V) (p : N) : TangentSpace J p →ₗ[ℝ] V :=
  ∑ i, ((inducedField J I j g p (C.leafE J j i p)).toLinearMap).smulRight (u i p)

include L in
theorem triple_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : Fin 3 → N → V) (p : N) (k : Fin 3) :
    C.triple J j u p (C.leafE J j k p) = u k p := by
  simp only [triple, LinearMap.sum_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, C.leafE_gram L, ite_smul, one_smul,
    zero_smul, Fintype.sum_ite_eq']

def divTriple (u : Fin 3 → N → ℝ) := C.leafDiv L (C.triple J j u)

/-- Divergence of the restricted second fundamental form. The derivative
and first tensor slots are the two directions traced here. -/
def divK (p : N) (v : TangentSpace J p) :=
  ∑ i, oneFormEquiv _ (Tensor.insert 0 (C.leafE J j i p)
    (Cap.along L.atlas (inducedField J I j g) (finBasis ℝ Harmonic.X) (C.leafE J j i)
      (External.two J (fun q => (C.leafK J j q).toBilinForm)) p)) v

end Setting
end Curvature.Connection
