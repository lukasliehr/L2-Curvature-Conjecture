import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Eigenvalue and determinant bounds

Lemma 60.1 (`st:xb-082:positive-matrix-bounds`, part09.tex lines 515–549).
All form inequalities are evaluated in the real Euclidean space.
-/

open Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_form_inner (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    z.ofLp ⬝ᵥ A *ᵥ z.ofLp = ⟪z, A.toEuclideanLin z⟫ := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

theorem matrix_eigen_sum (A : Matrix ι ι ℝ) (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (l : ι → ℝ) (he : ∀ i, A *ᵥ (e i).ofLp = l i • (e i).ofLp)
    (z : EuclideanSpace ℝ ι) :
    z.ofLp ⬝ᵥ A *ᵥ z.ofLp = ∑ i, l i * ⟪e i, z⟫ ^ 2 := by
  have h (i : ι) : A.toEuclideanLin (e i) = l i • e i := by
    change WithLp.toLp 2 (A *ᵥ (e i).ofLp) = _
    rw [he]
    rfl
  rw [matrix_form_inner]
  have hsum := congrArg A.toEuclideanLin (e.sum_repr z)
  rw [map_sum] at hsum
  rw [← hsum]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, h, real_inner_smul_right, real_inner_smul_right, e.repr_apply_apply,
    real_inner_comm (e i) z]
  ring

theorem positive_matrix_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hb : ∀ z : EuclideanSpace ℝ (Fin n),
      m * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ A *ᵥ z.ofLp ∧ z.ofLp ⬝ᵥ A *ᵥ z.ofLp ≤ M * ‖z‖ ^ 2) :
    (∃ (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (l : Fin n → ℝ),
      (∀ i, m ≤ l i ∧ l i ≤ M) ∧ (∀ i, A *ᵥ (e i).ofLp = l i • (e i).ofLp) ∧
      A.det = ∏ i, l i ∧ (∀ i, A⁻¹ *ᵥ (e i).ofLp = (l i)⁻¹ • (e i).ofLp)) ∧
    (m ^ n ≤ A.det ∧ A.det ≤ M ^ n) ∧
    ∀ z : EuclideanSpace ℝ (Fin n),
      M⁻¹ * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ A⁻¹ *ᵥ z.ofLp ∧
      z.ofLp ⬝ᵥ A⁻¹ *ᵥ z.ofLp ≤ m⁻¹ * ‖z‖ ^ 2 := by
  have ha := Matrix.isHermitian_iff_isSymm.mpr hA
  let e := ha.eigenvectorBasis
  let l := ha.eigenvalues
  have he (i : Fin n) : A *ᵥ (e i).ofLp = l i • (e i).ofLp := ha.mulVec_eigenvectorBasis i
  have hL (i : Fin n) : m ≤ l i ∧ l i ≤ M := by
    have hu : A.toEuclideanLin (e i) = l i • e i := by
      change WithLp.toLp 2 (A *ᵥ (e i).ofLp) = _
      rw [he]
      rfl
    have h := hb (e i)
    rw [matrix_form_inner, hu, real_inner_smul_right, real_inner_self_eq_norm_sq,
      e.orthonormal.1 i, one_pow, mul_one, mul_one, mul_one] at h
    exact h
  have hd : A.det = ∏ i, l i := ha.det_eq_prod_eigenvalues
  have hl (i : Fin n) : 0 < l i := hm.trans_le (hL i).1
  have hdet : m ^ n ≤ A.det ∧ A.det ≤ M ^ n := by
    rw [hd]
    constructor
    · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod (s := Finset.univ) (fun _ _ => hm.le)
          (fun i _ => (hL i).1)
    · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod (s := Finset.univ) (fun i _ => (hl i).le)
          (fun i _ => (hL i).2)
  have hu := isUnit_iff_ne_zero.mpr ((pow_pos hm n).trans_le hdet.1).ne'
  have hi (i : Fin n) : A⁻¹ *ᵥ (e i).ofLp = (l i)⁻¹ • (e i).ofLp := by
    have h : l i • A⁻¹ *ᵥ (e i).ofLp = (e i).ofLp := by
      rw [← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu,
        Matrix.one_mulVec]
    exact (inv_smul_smul₀ (hl i).ne' _).symm.trans (congrArg ((l i)⁻¹ • ·) h)
  refine ⟨⟨e, l, hL, he, hd, hi⟩, hdet, fun z => ?_⟩
  have hz : ‖z‖ ^ 2 = ∑ i, ⟪e i, z⟫ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (e.sum_sq_norm_inner_right z).symm
  rw [matrix_eigen_sum _ e (fun i => (l i)⁻¹) hi, hz, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hm.trans_le hmM) (hl i)).mpr (hL i).2) (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (hl i) hm).mpr (hL i).1) (sq_nonneg _)⟩

end Curvature
