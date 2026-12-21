import Curvature.Registration.Prefix.SquareSum
import Curvature.Regional.Atoms.Multiplier

/-!
# Square sums for the prefix induction

The upper bound for a single factor uses the norm of the
whole family. This controls the diagonal product on an arbitrary
countable cover, including when some of the entries are infinite.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.Prefix.Induction

open Sequence (ellTwo square_sum)
open Regional (le_of_square)
variable {ι J : Type*}

theorem ell_square (a : ι → ℝ≥0∞) : ellTwo a ^ 2 = ∑' i, a i ^ 2 := by
  rw [ellTwo,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

theorem ell_component (a : ι → ℝ≥0∞) (i : ι) : a i ≤ ellTwo a := by
  apply le_of_square
  rw [ell_square]
  exact ENNReal.le_tsum (f := fun i => a i ^ 2) i

theorem ell_mono {a b : ι → ℝ≥0∞} (h : ∀ i, a i ≤ b i) : ellTwo a ≤ ellTwo b := by
  apply le_of_square
  rw [ell_square,ell_square]
  exact ENNReal.tsum_le_tsum fun i => pow_le_pow_left₀ zero_le (h i) _

theorem ell_scale (x : ℝ≥0∞) (a : ι → ℝ≥0∞) :
    ellTwo (fun i => x * a i) = x * ellTwo a := by
  have he : ellTwo (fun i => x * a i) ^ 2 = (x * ellTwo a)^2 := by
    rw [ell_square,mul_pow,ell_square,← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => mul_pow _ _ _
  exact le_antisymm (le_of_square he.le) (le_of_square he.ge)

theorem ell_product {a : ι → ℝ≥0∞} {A : ℝ≥0∞} (ha : ∀ i, a i ≤ A) (b : ι → ℝ≥0∞) :
    ellTwo (fun i => a i * b i) ≤ A * ellTwo b :=
  (ell_mono fun i => mul_le_mul_left (ha i) (b i)).trans_eq (ell_scale A b)

theorem ell_diagonal (a b : ι → ℝ≥0∞) :
    ellTwo (fun i => a i * b i) ≤ ellTwo a * ellTwo b :=
  ell_product (ell_component a) b

theorem ell_finite_sum [Countable ι] (s : Finset J) (a : J → ι → ℝ≥0∞) :
    ellTwo (fun i => ∑ j ∈ s, a j i) ≤ ∑ j ∈ s, ellTwo (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ellTwo,ENNReal.zero_rpow_of_pos (show (0:ℝ) < 2⁻¹ by positivity)]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (square_sum (a := a j) (b := fun i => ∑ k ∈ s, a k i) (fun _ => le_rfl)).trans
      (add_le_add le_rfl ih)

end Curvature.Registration.Prefix.Induction
