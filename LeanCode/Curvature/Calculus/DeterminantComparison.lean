import Curvature.Measure.SpectralBounds
import Curvature.Analysis.PositiveMatrix

/-!
# Determinant comparison in three Cartesian coordinates

Part 7, `st:fm035-1:determinant-comparison`. The three eigenvalues
are indexed with multiplicity. For the coordinate version the input
quadratic comparison uses the explicit sum of squares.
-/

open Matrix Set
open scoped Real
noncomputable section

namespace Curvature.DeterminantComparison

variable {G : Matrix (Fin 3) (Fin 3) ℝ} {Q : ℝ}

theorem bounds (hs : G.IsSymm) (hq : 1 ≤ Q)
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), Q⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ Q * ‖v‖^2) :
    let e := (isHermitian_iff_isSymm.mpr hs).eigenvalues
    (∀ i, e i ∈ Icc Q⁻¹ Q) ∧ G.det = (∏ i, e i) ∧
      Q ^ (-(3:ℝ)/2) ≤ √G.det ∧ √G.det ≤ Q ^ (3/2:ℝ) := by
  intro e
  have hp := zero_lt_one.trans_le hq
  have hg := isHermitian_iff_isSymm.mpr hs
  obtain ⟨_,⟨hl,hu⟩,_⟩ := positive_matrix_bounds hs (inv_pos.mpr hp)
    ((inv_le_one_of_one_le₀ hq).trans hq) h
  have he : Q ^ (3/2:ℝ) = Real.sqrt (Q ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hp.le]
    norm_num
  refine ⟨(spectral_bounds hg Q⁻¹ Q).mp h, hg.det_eq_prod_eigenvalues, ?_,
    (Real.sqrt_le_sqrt hu).trans_eq he.symm⟩
  rw [neg_div, Real.rpow_neg hp.le, he, ← Real.sqrt_inv, ← inv_pow]
  exact Real.sqrt_le_sqrt hl

theorem cartesian (hs : G.IsSymm) (hq : 1 ≤ Q)
    (h : ∀ v : Fin 3 → ℝ, Q⁻¹ * (∑ i, v i ^ 2) ≤ v ⬝ᵥ G *ᵥ v ∧
      v ⬝ᵥ G *ᵥ v ≤ Q * ∑ i, v i ^ 2) :
    let e := (isHermitian_iff_isSymm.mpr hs).eigenvalues
    (∀ i, e i ∈ Icc Q⁻¹ Q) ∧ G.det = (∏ i, e i) ∧
      Q ^ (-(3:ℝ)/2) ≤ √G.det ∧ √G.det ≤ Q ^ (3/2:ℝ) :=
  bounds hs hq fun v => by rw [EuclideanSpace.real_norm_sq_eq]; exact h v.ofLp

end Curvature.DeterminantComparison
