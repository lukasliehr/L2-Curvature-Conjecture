import Curvature.Connection.Entries.Rotation
import Curvature.Coulomb.Data.AccelerationSource
import Curvature.Coulomb.Setting
import Curvature.Geometry.TimeCut.Transport
import Curvature.Measure.Coarea.NullSetting.Smooth
import Curvature.Optical.ShortNull.Ambient

/-!
# The spatial connection array and the external rotational one-form

For Lemma `st:coulomb-restart:intrinsic`. On a leaf the array `A = (A_{e₁},A_{e₂},A_{e₃})` is a
function with values in three real `4 × 4` matrices. The external one-form `Γ(X) = (A_X)_rot` of
tangent vectors is the rotational connection of the leaf frame. At each point `|Γ| ≤ |A|` and
`|∇Γ| ≤ |dA| + |A|²`, since `(∇_{e_j}Γ)(e_i) = e_j(Γ_i) - r_j^l_i Γ_l`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Restart

open Connection (Level Mat Setting rot)
open DivCurl (arrayNorm arrayNorm_add arrayNorm_contract arrayNorm_nonneg arrayNorm_reindex
  arrayNorm_sq)
open Harmonic (X)

/-- The Euclidean space of the entries of three real `4 × 4` matrices. -/
abbrev Triple := EuclideanSpace ℝ (Fin 3 × Fin 4 × Fin 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)
variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] {s : ℝ} {j : N → M}

/-- The array `A = (A_{e₁},A_{e₂},A_{e₃})` on the leaf. -/
def spatialArray (j : N → M) (p : N) : Triple :=
  WithLp.toLp 2 fun k => C.spatialA k.1 (j p) k.2.1 k.2.2

/-- The external one-form `Γ(X) = (A_X)_rot` for tangent `X`. -/
def external (j : N → M) : Field N Mat₃ 1 := covector fun p =>
  { toFun := fun v => rot (C.Aform (j p) (mfderiv 𝓘(ℝ, X) I j p v))
    map_add' := fun v w => by
      rw [map_add, map_add]
      rfl
    map_smul' := fun c v => by
      rw [map_smul, map_smul]
      rfl }

variable [IsManifold 𝓘(ℝ, X) ∞ N] (L : Level I 𝓘(ℝ, X) t s j)

include L in
/-- The spatial frame of the setting is a smooth orthonormal frame of the leaf. -/
theorem leaf_frame : Frame (inducedField 𝓘(ℝ, X) I j g) (C.leafE 𝓘(ℝ, X) j) where
  smooth i := (Optical.ShortNull.contMDiff_field (C.smooth_leafE L i)).contMDiffOn
  orthonormal := C.leafE_gram L

/-- `(A_X)_rot` is the rotational connection of the leaf frame. -/
theorem external_eq :
    external C j = rotational (C.spatial L).toSmoothMetric (C.leafE 𝓘(ℝ, X) j) := by
  funext p
  refine MultilinearMap.ext fun v => ?_
  ext a b
  rw [rotational_apply, C.leafDerivative L, map_sum, sum_apply]
  simp only [map_smul, smul_apply, C.leafE_gram L, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

include L in
theorem external_smooth : Smooth (external C j) := by
  rw [external_eq C L]
  exact rotational_smooth (C.spatial L) (leaf_frame C L)

include L in
/-- The values of the one-form have skew entries. -/
theorem external_skew (p : N) (v : Fin 1 → TangentSpace 𝓘(ℝ, X) p) :
    external C j p v ∈ Skew₃ := by
  rw [external_eq C L]
  exact rotational_skew (C.spatial L) (leaf_frame C L) p v

include L in
theorem external_frame (p : N) (i : Fin 3) :
    external C j p ![C.leafE 𝓘(ℝ, X) j i p] = C.r i (j p) := by
  change rot (C.Aform (j p) (mfderiv 𝓘(ℝ, X) I j p (C.leafE 𝓘(ℝ, X) j i p))) = _
  rw [C.push_leafE L]
  rfl

section Values

variable {V W κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W]

omit [IsManifold 𝓘(ℝ, X) ∞ N] in
theorem smooth_combination [Fintype κ] (e : κ → V) {c : κ → N → ℝ} {f : N → V}
    (hc : ∀ k, ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, ℝ) ∞ (c k)) (hf : ∀ p, f p = ∑ k, c k p • e k) :
    ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, V) ∞ f := by
  rw [funext hf]
  exact contMDiff_finsetSum fun k _ => (hc k).smul contMDiff_const

omit [IsManifold 𝓘(ℝ, X) ∞ N] in
theorem derivative_linear (T : V →L[ℝ] W) {f : N → V} (hf : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, V) ∞ f)
    (p : N) (v : TangentSpace 𝓘(ℝ, X) p) :
    mvfderiv 𝓘(ℝ, X) (fun q => T (f q)) p v = T (mvfderiv 𝓘(ℝ, X) f p v) := by
  have h := (T.hasFDerivAt.hasMFDerivAt).comp p ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt
  exact DFunLike.congr_fun h.mfderiv v

end Values

omit [IsManifold 𝓘(ℝ, X) ∞ N] in
include L in
theorem entry_smooth (i : Fin 3) (a b : Fin 4) :
    ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, ℝ) ∞ fun p => C.spatialA i (j p) a b :=
  Coarea.scalar_contMDiff ((C.smooth_A i.succ a b).comp L.extension)

omit [IsManifold 𝓘(ℝ, X) ∞ N] in
include L in
theorem spatialArray_smooth : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Triple) ∞ (spatialArray C j) := by
  refine smooth_combination (fun k => EuclideanSpace.single k (1 : ℝ))
    (fun k => entry_smooth C L k.1 k.2.1 k.2.2) fun p => ?_
  exact ((EuclideanSpace.basisFun _ ℝ).sum_repr (spatialArray C j p)).symm.trans
    (Finset.sum_congr rfl fun k _ => by rw [EuclideanSpace.basisFun_apply]; rfl)

omit [IsManifold 𝓘(ℝ, X) ∞ N] in
include L in
/-- The entries of `dA` are the derivatives of the entries of `A`. -/
theorem derivative_entry (p : N) (v : TangentSpace 𝓘(ℝ, X) p) (i : Fin 3) (a b : Fin 4) :
    mvfderiv 𝓘(ℝ, X) (fun q => C.spatialA i (j q) a b) p v =
      mvfderiv 𝓘(ℝ, X) (spatialArray C j) p v (i, a, b) :=
  derivative_linear (EuclideanSpace.proj (i, a, b) : Triple →L[ℝ] ℝ) (spatialArray_smooth C L) p v

section Pointwise

/-- The square of the norm of `A`. -/
theorem triple_sq (B : Triple) : ‖B‖ ^ 2 = ∑ i, ∑ a, ∑ b, B (i, a, b) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _

/-- The rotational entries are a part of all entries. -/
theorem rotational_part (f : Fin 4 → Fin 4 → ℝ) :
    ∑ α : Fin 3, ∑ β : Fin 3, f α.succ β.succ ^ 2 ≤ ∑ a, ∑ b, f a b ^ 2 := by
  rw [Fin.sum_univ_succ fun a => ∑ b, f a b ^ 2]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun b _ => sq_nonneg _)
    (Finset.sum_le_sum fun α _ => ?_)
  rw [Fin.sum_univ_succ fun b => f α.succ b ^ 2]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem rotational_norm (B : Triple) :
    arrayNorm (fun x : Fin 3 × Fin 3 × Fin 3 => B (x.1, x.2.1.succ, x.2.2.succ)) ≤ ‖B‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg B)
  rw [arrayNorm_sq, triple_sq, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact rotational_part fun a b => B (i, a, b)

variable (p : N)

include L in
/-- The pointwise bound `|Γ| ≤ |A|`. -/
theorem external_length : length (C.spatial L) (external C j) p ≤ ‖spatialArray C j p‖ := by
  have hF := leaf_frame C L
  rw [matrix_one (C.spatial L) (hF.ortho p)]
  refine (le_of_eq ?_).trans (rotational_norm _)
  refine congrArg arrayNorm (funext fun x => ?_)
  rw [hF.basis_apply, external_frame C L]
  rfl

/-- The covariant derivative on the frame, `(∇_{e_j}Γ)(e_i) = e_j(Γ_i) - r_j^l_i Γ_l`. -/
theorem external_derivative (k i α β : Fin 3) :
    cov (C.spatial L).toSmoothMetric (external C j) p
        ![C.leafE 𝓘(ℝ, X) j k p, C.leafE 𝓘(ℝ, X) j i p] α β =
      mvfderiv 𝓘(ℝ, X) (spatialArray C j) p (C.leafE 𝓘(ℝ, X) j k p) (i, α.succ, β.succ) -
        ∑ l, C.r k (j p) l i * C.r l (j p) α β := by
  have hF := leaf_frame C L
  rw [cov_matrix (C.spatial L) (external_smooth C L) (hF.smooth i)]
  have he : (fun q => external C j q ![C.leafE 𝓘(ℝ, X) j i q] α β) =
      fun q => C.spatialA i (j q) α.succ β.succ := by
    funext q
    rw [external_frame C L]
    rfl
  rw [he, derivative_entry C L]
  refine congrArg _ ?_
  rw [C.leafDerivative_frame L]
  have hs (w : TangentSpace 𝓘(ℝ, X) p) : external C j p ![w] =
      rot (C.Aform (j p) (mfderiv 𝓘(ℝ, X) I j p w)) := rfl
  rw [hs, map_sum, map_sum]
  have hr (f : Fin 3 → Mat) : rot (∑ l, f l) α β = ∑ l, rot (f l) α β := by
    change (∑ l, f l) α.succ β.succ = _
    rw [Matrix.sum_apply]
    rfl
  rw [hr]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, map_smul, C.push_leafE L]
  rfl

/-- The pointwise bound `|∇Γ| ≤ |dA| + |A|²`. -/
theorem external_derivative_length :
    length (C.spatial L) (cov (C.spatial L).toSmoothMetric (external C j)) p ≤
      length (C.spatial L) (differential (spatialArray C j)) p +
        ‖spatialArray C j p‖ * ‖spatialArray C j p‖ := by
  have hF := leaf_frame C L
  let D (k : Fin 3) : Triple :=
    mvfderiv 𝓘(ℝ, X) (spatialArray C j) p (C.leafE 𝓘(ℝ, X) j k p)
  let P (x : Fin 3 × Fin 3 × Fin 3 × Fin 3) : ℝ := D x.1 (x.2.1, x.2.2.1.succ, x.2.2.2.succ)
  let R (x : (Fin 3 × Fin 3) × Fin 3) : ℝ := -C.r x.1.1 (j p) x.2 x.1.2
  let S (x : Fin 3 × (Fin 3 × Fin 3)) : ℝ := C.r x.1 (j p) x.2.1 x.2.2
  let Q (x : Fin 3 × Fin 3 × Fin 3 × Fin 3) : ℝ :=
    ∑ l, R ((x.1, x.2.1), l) * S (l, (x.2.2.1, x.2.2.2))
  have hS : arrayNorm S ≤ ‖spatialArray C j p‖ := rotational_norm (spatialArray C j p)
  have hR : arrayNorm R ≤ ‖spatialArray C j p‖ := by
    refine le_trans (le_of_eq ?_) hS
    rw [arrayNorm, arrayNorm]
    refine congrArg Real.sqrt ?_
    simp only [R, S, neg_sq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have hQ : arrayNorm Q ≤ ‖spatialArray C j p‖ * ‖spatialArray C j p‖ := by
    have h := arrayNorm_reindex (Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3 × Fin 3)).symm
      fun u : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) => ∑ l, R (u.1, l) * S (l, u.2)
    exact (le_of_eq h).trans ((arrayNorm_contract R S).trans
      (mul_le_mul hR hS (arrayNorm_nonneg S) (norm_nonneg _)))
  have hP : arrayNorm P ≤ length (C.spatial L) (differential (spatialArray C j)) p := by
    rw [length_differential_frame (C.spatial L) (hF.ortho p), arrayNorm]
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := pow_le_pow_left₀ (arrayNorm_nonneg _) (rotational_norm (D k)) 2
    rw [arrayNorm_sq] at h
    rw [hF.basis_apply]
    exact h
  rw [matrix_two (C.spatial L) (hF.ortho p)]
  refine (le_of_eq ?_).trans ((arrayNorm_add P Q).trans (add_le_add hP hQ))
  refine congrArg arrayNorm (funext fun x => ?_)
  rw [hF.basis_apply, hF.basis_apply, external_derivative C L, Pi.add_apply, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => (neg_mul _ _).symm)

end Pointwise

end Curvature.Coulomb.Restart
