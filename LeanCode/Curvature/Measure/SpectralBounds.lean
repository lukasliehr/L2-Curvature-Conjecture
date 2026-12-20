import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadratic form bounds in an orthonormal eigenbasis

Part 3, Lemma 13.4 (`st:fm013-1:spectral-bounds`). The eigenbasis is
the one provided by the real Hermitian spectral theorem. The inverse
equations retain the same basis and the same indexing of eigenvalues.
-/

open Matrix
open scoped RealInnerProductSpace Matrix

namespace Curvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}

theorem spectral_expansion (hH : H.IsHermitian) (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 = ∑ i, ⟪hH.eigenvectorBasis i, v⟫ ^ 2 ∧
    (v.ofLp ⬝ᵥ H *ᵥ v.ofLp) = ∑ i,
      hH.eigenvalues i * ⟪hH.eigenvectorBasis i, v⟫ ^ 2 := by
  let e := hH.eigenvectorBasis
  let T := H.toEuclideanLin
  have he (i) : T (e i) = hH.eigenvalues i • e i := by
    apply PiLp.ext
    intro k
    exact congrFun (hH.mulVec_eigenvectorBasis i) k
  have hs : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hv : (v.ofLp ⬝ᵥ H *ᵥ v.ofLp) = ⟪T v, v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  constructor
  · rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm v, sq]
  · rw [hv, ← e.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs, he, real_inner_smul_right, real_inner_comm v, mul_assoc, ← sq]

theorem spectral_bounds (hH : H.IsHermitian) (a b : ℝ) :
    (∀ v : EuclideanSpace ℝ ι, a * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ H *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ H *ᵥ v.ofLp ≤ b * ‖v‖ ^ 2) ↔
    ∀ i, a ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ b := by
  constructor
  · intro h i
    have he : hH.eigenvalues i = (hH.eigenvectorBasis i).ofLp ⬝ᵥ
        H *ᵥ (hH.eigenvectorBasis i).ofLp := by
      simpa only [star_trivial, RCLike.re_to_real] using hH.eigenvalues_eq i
    rw [he]
    simpa only [OrthonormalBasis.norm_eq_one, one_pow, mul_one] using h (hH.eigenvectorBasis i)
  · intro h v
    obtain ⟨hn, hv⟩ := spectral_expansion hH v
    rw [hn, hv, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _),
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i).2 (sq_nonneg _)⟩

theorem inverse_eigenvalues (hH : H.IsHermitian) (h : ∀ i, hH.eigenvalues i ≠ 0) :
    IsUnit H.det ∧ ∀ i, H⁻¹ *ᵥ (hH.eigenvectorBasis i).ofLp =
      (hH.eigenvalues i)⁻¹ • (hH.eigenvectorBasis i).ofLp := by
  have hu : IsUnit H.det := by
    rw [hH.det_eq_prod_eigenvalues, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simpa using h i
  refine ⟨hu, fun i ↦ ?_⟩
  have he : H⁻¹ *ᵥ H *ᵥ (hH.eigenvectorBasis i).ofLp = (hH.eigenvectorBasis i).ofLp := by
    rw [mulVec_mulVec, H.nonsing_inv_mul hu, one_mulVec]
  rw [hH.mulVec_eigenvectorBasis, mulVec_smul] at he
  exact (inv_smul_smul₀ (h i) _).symm.trans
    (congrArg (fun v ↦ (hH.eigenvalues i)⁻¹ • v) he)

end Curvature
