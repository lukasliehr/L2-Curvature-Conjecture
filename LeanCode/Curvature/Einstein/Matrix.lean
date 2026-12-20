import Curvature.LinearAlgebra.Inverse
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Matrix inversion in the Euclidean operator norm

Lemma 27.5 (`st:fm029-1:calculus-bridges`), parts (1) and (4).
The scope `Matrix.Norms.L2Operator` identifies the norm with that of
the endomorphism of Euclidean space.
-/

open Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology Ring

namespace Curvature.Einstein

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_inverse_differential {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    ContDiffAt ℝ ∞ (fun B : Matrix ι ι ℝ => B⁻¹) A ∧
    ∀ H, fderiv ℝ (fun B : Matrix ι ι ℝ => B⁻¹) A H = -A⁻¹ * H * A⁻¹ := by
  obtain ⟨u, rfl⟩ := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hA)
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  refine ⟨contDiffAt_ringInverse ℝ u, fun H => ?_⟩
  rw [fderiv_inverse u, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Ring.inverse_unit, neg_mul, neg_mul]

/-- The inverse is smooth on the open nonsingular locus and is two-sided. -/
theorem matrix_inverse_smooth (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsOpen {A : Matrix ι ι ℝ | A.det ≠ 0} ∧
    ContDiffOn ℝ ∞ (fun A : Matrix ι ι ℝ => A⁻¹) {A | A.det ≠ 0} ∧
    ∀ A : Matrix ι ι ℝ, A.det ≠ 0 → A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 :=
  ⟨(matrix_inverse ι).1, fun _ h => (matrix_inverse_differential h).1.contDiffWithinAt,
    (matrix_inverse ι).2.2⟩

/-- The Neumann series in the same norm, with both inverse identities. -/
theorem matrix_neumann [Nonempty ι] (A : Matrix ι ι ℝ) (hA : ‖A‖ < 1) :
    HasSum (fun n : ℕ => (-A) ^ n) (1 + A)⁻¹ ∧
    (1 + A) * (1 + A)⁻¹ = 1 ∧ (1 + A)⁻¹ * (1 + A) = 1 ∧
    ‖(1 + A)⁻¹‖ ≤ (1 - ‖A‖)⁻¹ := by
  have hn : ‖-A‖ < 1 := by rwa [norm_neg]
  have hu : IsUnit (1 + A) := by simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hn
  have hs : HasSum (fun n : ℕ => (-A) ^ n) (1 + A)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    simpa only [sub_neg_eq_add] using hasSum_geom_series_inverse (-A) hn
  have hdet := isUnit_iff_ne_zero.mp ((1 + A).isUnit_iff_isUnit_det.mp hu)
  obtain ⟨hr, hl⟩ := (matrix_inverse ι).2.2 (1 + A) hdet
  have hb := tsum_geometric_le_of_norm_lt_one (-A) hn
  rw [hs.tsum_eq, norm_neg, norm_one, sub_self, zero_add] at hb
  exact ⟨hs, hr, hl, hb⟩

end Curvature.Einstein
