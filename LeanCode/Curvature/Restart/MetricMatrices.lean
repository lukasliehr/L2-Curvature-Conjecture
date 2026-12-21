import Curvature.Restart.MetricMatrices.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Positive metric matrix comparisons

Part 20, `st:fm205-1:metric-matrices`. The relative matrix need not
be symmetric. Conjugate it to a symmetric matrix before applying
the eigenvalue bound. Equality of characteristic polynomials also
records that all its eigenvalues are real, with multiplicity.
-/

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius Real Topology
noncomputable section

namespace Curvature.Restart.MetricMatrices

variable {n : ℕ} {g h : Mat n} {b : ℝ}

theorem congruence (P : Mat n) (hp : P.IsSymm) (g : Mat n) (x : Fin n → ℝ) :
    q (P*g*P) x = q g (P *ᵥ x) := by
  rw [q,q,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,hp.eq]

theorem normalize (hg : g.PosDef) (hh : h.PosDef) (hcomp : Between b g h) :
    ∃ T : Mat n, T.IsSymm ∧ (g⁻¹*h).charpoly = T.charpoly ∧ T.det = h.det / g.det ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        b⁻¹ * ‖v‖^2 ≤ q T v.ofLp ∧ q T v.ofLp ≤ b * ‖v‖^2 := by
  obtain ⟨S,⟨hs,he⟩,_⟩ := MatrixBounds.square_root hg
  let P := S⁻¹
  have hp : P.IsSymm := (isHermitian_iff_isSymm.mp hs.isHermitian).inv
  have he' : P*P = g⁻¹ := by
    change S⁻¹ * S⁻¹ = g⁻¹
    rw [← sq,Matrix.inv_pow',he]
  have hid : P*g*P = 1 := by
    have hu := isUnit_iff_ne_zero.mpr hs.det_pos.ne'
    change S⁻¹ * g * S⁻¹ = 1
    rw [← he,sq,← Matrix.mul_assoc,nonsing_inv_mul _ hu,one_mul,mul_nonsing_inv _ hu]
  refine ⟨P*h*P,?_,?_,?_,?_⟩
  · rw [Matrix.IsSymm,transpose_mul,transpose_mul,hp.eq,(isHermitian_iff_isSymm.mp hh.isHermitian).eq,
      Matrix.mul_assoc]
  · rw [← he',Matrix.mul_assoc,Matrix.charpoly_mul_comm P (P*h)]
  · have hd := congrArg Matrix.det he'
    rw [det_mul,det_nonsing_inv g,Ring.inverse_eq_inv] at hd
    rw [det_mul,det_mul,mul_right_comm,hd,div_eq_inv_mul]
  · intro v
    have hv : q g (P *ᵥ v.ofLp) = ‖v‖^2 := by
      rw [← congruence P hp,hid,q]
      simpa only [transpose_one,one_mul,euclideanOperator_one] using
        gram_matrix_form (1:Mat n) v
    rw [congruence P hp,← hv]
    exact hcomp _

theorem spectrum_det (hg : g.PosDef) (hh : h.PosDef) (hb : 1 ≤ b) (hcomp : Between b g h) :
    (g⁻¹*h).charpoly.Splits ∧ spectrum ℝ (g⁻¹*h) ⊆ Icc b⁻¹ b ∧
    b⁻¹ ^ n ≤ h.det / g.det ∧ h.det / g.det ≤ b ^ n := by
  obtain ⟨T,ht,hpoly,hd,hq⟩ := normalize hg hh hcomp
  have hT := isHermitian_iff_isSymm.mpr ht
  have hp := zero_lt_one.trans_le hb
  have hdet := (positive_matrix_bounds ht (inv_pos.mpr hp)
    ((inv_le_one_of_one_le₀ hb).trans hb) hq).2.1
  refine ⟨hpoly.symm ▸ hT.splits_charpoly,?_,by rw [← hd]; exact hdet⟩
  intro t ht'
  have ht'' : t ∈ spectrum ℝ T := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,← hpoly]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp ht'
  rw [hT.spectrum_real_eq_range_eigenvalues] at ht''
  obtain ⟨i,rfl⟩ := ht''
  have he : T.toEuclideanLin (hT.eigenvectorBasis i) =
      hT.eigenvalues i • hT.eigenvectorBasis i := by
    change WithLp.toLp 2 (T *ᵥ (hT.eigenvectorBasis i).ofLp) = _
    rw [hT.mulVec_eigenvectorBasis]
    rfl
  have H := hq (hT.eigenvectorBasis i)
  rw [q,matrix_form_inner,he,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hT.eigenvectorBasis.orthonormal.1 i,one_pow,mul_one,mul_one,mul_one] at H
  exact H

theorem determinant_ratio (hg : g.PosDef) (hh : h.PosDef)
    (hb : 1 ≤ b) (hcomp : Between b g h) :
    b ^ (-((n:ℝ)/2)) ≤ √(h.det / g.det) ∧ √(h.det / g.det) ≤ b ^ ((n:ℝ)/2) := by
  obtain ⟨_,_,hl,hu⟩ := spectrum_det hg hh hb hcomp
  have hp := zero_lt_one.trans_le hb
  have hh' : 0 ≤ h.det / g.det := div_nonneg hh.det_pos.le hg.det_pos.le
  rw [Real.rpow_neg hp.le,Real.rpow_div_two_eq_sqrt _ hp.le,Real.rpow_natCast,← inv_pow]
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [pow_right_comm,inv_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hh']
    exact hl
  · apply le_of_sq_le_sq _ (by positivity)
    rw [pow_right_comm,Real.sq_sqrt hp.le,Real.sq_sqrt hh']
    exact hu

/-- All conclusions for two comparable positive metrics in one basis. -/
theorem metric_matrices (hg : g.PosDef) (hh : h.PosDef) (hb : 1 ≤ b) (hc : Between b g h) :
    spectrum ℝ (g⁻¹*h) ⊆ Icc b⁻¹ b ∧ Between b g⁻¹ h⁻¹ ∧
      b ^ (-((n:ℝ)/2)) ≤ √(h.det / g.det) ∧ √(h.det / g.det) ≤ b ^ ((n:ℝ)/2) :=
  ⟨(spectrum_det hg hh hb hc).2.1,inverse hg hh hb hc,determinant_ratio hg hh hb hc⟩

end Curvature.Restart.MetricMatrices
