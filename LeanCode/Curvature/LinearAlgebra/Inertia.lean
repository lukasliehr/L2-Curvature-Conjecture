import Curvature.LinearAlgebra.Diagonal
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Congruence and signs of real symmetric matrices

Lemma 27.2 (`st:xb-029:inertia`). Use the intrinsic maximal dimensions
`sigPos` and `sigNeg` for the quadratic form on the coordinate vector
space. Each eigenvector contributes one sign, so repeated eigenvalues
are counted as many times as they occur in an orthonormal eigenbasis.
-/

open Matrix Module Set
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Symmetric

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ}

def positiveIndex (A : Matrix ι ι ℝ) : ℕ := sigPos A.toQuadraticForm'
def negativeIndex (A : Matrix ι ι ℝ) : ℕ := sigNeg A.toQuadraticForm'

/-- The order characterization of the two indices. -/
theorem maximal_dimensions (A : Matrix ι ι ℝ) :
    IsGreatest {r | ∃ W : Submodule ℝ (ι → ℝ), finrank ℝ W = r ∧
      (A.toQuadraticForm'.restrict W).PosDef} (positiveIndex A) ∧
    IsGreatest {r | ∃ W : Submodule ℝ (ι → ℝ), finrank ℝ W = r ∧
      ((-A.toQuadraticForm').restrict W).PosDef} (negativeIndex A) :=
  ⟨sigPos_isGreatest _, sigNeg_isGreatest _⟩

theorem quadratic_apply (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    A.toQuadraticForm' x = x ⬝ᵥ A *ᵥ x :=
  Matrix.toLinearMap₂'_apply' _ _ _

omit [DecidableEq ι] in
theorem inner_eq_dot (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]

/-- Signature of an arbitrary orthonormal diagonalization. -/
theorem eigenbasis_indices (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (w : κ → ℝ)
    (hb : ∀ i, A *ᵥ (b i).ofLp = w i • (b i).ofLp) :
    positiveIndex A = {i | 0 < w i}.ncard ∧ negativeIndex A = {i | w i < 0}.ncard := by
  let c := b.toBasis.map (WithLp.linearEquiv 2 ℝ (ι → ℝ))
  have hd (i j : κ) :
      Matrix.toLinearMap₂' ℝ A (c i) (c j) = if i = j then w i else 0 := by
    rw [Matrix.toLinearMap₂'_apply']
    change (b i).ofLp ⬝ᵥ A *ᵥ (b j).ofLp = _
    rw [hb, dotProduct_smul, ← inner_eq_dot]
    by_cases h : i = j
    · subst j
      simp
    · rw [if_neg h, b.inner_eq_zero h, smul_zero]
  exact (diagonal_signature hd).symm

/-- **Lemma 27.2** (`st:xb-029:inertia`), sign counts from the full
indexed spectrum. -/
theorem eigenvalue_counts (hA : A.IsSymm) :
    positiveIndex A = {i | 0 < (isHermitian_iff_isSymm.mpr hA).eigenvalues i}.ncard ∧
    negativeIndex A = {i | (isHermitian_iff_isSymm.mpr hA).eigenvalues i < 0}.ncard :=
  eigenbasis_indices _ _ (isHermitian_iff_isSymm.mpr hA).mulVec_eigenvectorBasis

/-- The same indexing gives exactly the roots of the characteristic
polynomial as a multiset. -/
theorem eigenvalue_multiplicities (hA : A.IsSymm) :
    A.charpoly.roots =
      Finset.univ.val.map (isHermitian_iff_isSymm.mpr hA).eigenvalues := by
  exact (isHermitian_iff_isSymm.mpr hA).roots_charpoly_eq_eigenvalues

/-- Congruence pulls the quadratic form back along the given coordinate
change. The identity itself holds for nonsymmetric matrices as well. -/
theorem congruence_equiv (A : Matrix ι ι ℝ) {C : Matrix ι ι ℝ} (hC : IsUnit C) :
    QuadraticMap.Equivalent (Cᵀ * A * C).toQuadraticForm' A.toQuadraticForm' := by
  refine ⟨⟨C.toLinearEquiv' hC.invertible, fun x => ?_⟩⟩
  change A.toQuadraticForm' (C *ᵥ x) = _
  rw [quadratic_apply, quadratic_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Cᵀ, ← mulVec_transpose, transpose_transpose]

theorem inertia_congruence (A : Matrix ι ι ℝ) {C : Matrix ι ι ℝ} (hC : IsUnit C) :
    positiveIndex (Cᵀ * A * C) = positiveIndex A ∧
    negativeIndex (Cᵀ * A * C) = negativeIndex A :=
  ⟨(congruence_equiv A hC).sigPos_eq, (congruence_equiv A hC).sigNeg_eq⟩

private theorem inv_mulVec_aux {M N : Matrix ι ι ℝ} (h : N * M = 1)
    {t : ℝ} {x : ι → ℝ} (hx : M *ᵥ x = t • x) : N *ᵥ x = t⁻¹ • x := by
  have he : x = t • (N *ᵥ x) := by
    rw [← Matrix.mulVec_smul, ← hx, mulVec_mulVec, h, one_mulVec]
  by_cases ht : t = 0
  · rw [ht, zero_smul] at he
    rw [he, mulVec_zero, smul_zero]
  · exact ((inv_smul_smul₀ ht _).symm.trans (congrArg (t⁻¹ • ·) he.symm))

/-- The eigenspaces themselves correspond, including all vectors in a
repeated eigenspace. At zero both sides contain only the zero vector. -/
theorem inverse_eigenspaces (hu : IsUnit A) (t : ℝ) :
    Module.End.eigenspace (Matrix.toLin' A⁻¹) t⁻¹ =
      Module.End.eigenspace (Matrix.toLin' A) t := by
  have hd := A.isUnit_iff_isUnit_det.mp hu
  ext x
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff,
    Matrix.toLin'_apply, Matrix.toLin'_apply]
  exact ⟨fun h => by simpa only [inv_inv] using inv_mulVec_aux (A.mul_nonsing_inv hd) h,
    inv_mulVec_aux (A.nonsing_inv_mul hd)⟩

theorem inverse_eigenbasis (hA : A.IsSymm) (hu : IsUnit A) (i : ι) :
    let h := isHermitian_iff_isSymm.mpr hA
    h.eigenvalues i ≠ 0 ∧
      A⁻¹ *ᵥ (h.eigenvectorBasis i).ofLp =
        (h.eigenvalues i)⁻¹ • (h.eigenvectorBasis i).ofLp := by
  let h := isHermitian_iff_isSymm.mpr hA
  have he := h.mulVec_eigenvectorBasis i
  have hi := A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hu)
  refine ⟨fun hz => ?_, inv_mulVec_aux hi he⟩
  change h.eigenvalues i = 0 at hz
  rw [hz, zero_smul] at he
  have hv := congrArg (fun x => A⁻¹ *ᵥ x) he
  simp only [mulVec_mulVec, hi, one_mulVec, mulVec_zero] at hv
  have hz' : h.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 hv
  exact (h.eigenvectorBasis.toBasis.ne_zero i) hz'

theorem inertia_inverse (hA : A.IsSymm) (hu : IsUnit A) :
    (A⁻¹).IsSymm ∧ positiveIndex A⁻¹ = positiveIndex A ∧
      negativeIndex A⁻¹ = negativeIndex A := by
  have hh : (A⁻¹).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]
  let h := isHermitian_iff_isSymm.mpr hA
  have hi := eigenbasis_indices (A := A⁻¹) h.eigenvectorBasis (fun i => (h.eigenvalues i)⁻¹)
    fun i => (inverse_eigenbasis hA hu i).2
  have hs := eigenvalue_counts hA
  exact ⟨hh, hi.1.trans (by simpa only [inv_pos] using hs.1.symm),
    hi.2.trans (by simpa only [inv_neg''] using hs.2.symm)⟩

end Curvature.Symmetric
