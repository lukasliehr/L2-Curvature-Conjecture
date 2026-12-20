import Curvature.Calculus.PowerSeries
import Curvature.Measure.SpectralBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Sum

/-!
# Real matrix and exponential identities in the elliptic estimates

Part 2, Remark 7.1 (`st:elliptic:background`), items B9 and B16.
The Frobenius norm is selected explicitly. The multiplication bound
requires no normalization of the identity.
-/

open Matrix
open scoped Matrix.Norms.Frobenius ContDiff

namespace Curvature.Elliptic

theorem commuting_exponential {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    {a b : A} (h : Commute a b) :
    NormedSpace.exp (a+b) = NormedSpace.exp a * NormedSpace.exp b :=
  NormedSpace.exp_add_of_commute h

theorem real_exponential_series {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (a : A) :
    NormedSpace.exp a = ∑' n, ((n.factorial : ℝ)⁻¹) • a ^ n :=
  congrFun (NormedSpace.exp_eq_tsum ℝ) a

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frobenius_norm (A B : Matrix ι ι ℝ) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) ∧ ‖A * B‖ ≤ ‖A‖ * ‖B‖ ∧
    CompleteSpace (Matrix ι ι ℝ) := by
  refine ⟨?_, Matrix.frobenius_norm_mul _ _, FiniteDimensional.complete ℝ _⟩
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    Real.sqrt_eq_rpow]

theorem frobenius_exponential {A B : Matrix ι ι ℝ} (h : Commute A B) :
    NormedSpace.exp (A+B) = NormedSpace.exp A * NormedSpace.exp B ∧
    NormedSpace.exp A = ∑' n, ((n.factorial : ℝ)⁻¹) • A ^ n := by
  letI : CompleteSpace (Matrix ι ι ℝ) := FiniteDimensional.complete ℝ _
  letI : NormedAlgebra ℚ (Matrix ι ι ℝ) :=
    RestrictScalars.normedAlgebra ℚ ℝ (Matrix ι ι ℝ)
  exact ⟨commuting_exponential h, real_exponential_series A⟩

theorem real_spectral_decomposition {A : Matrix ι ι ℝ} (h : A.IsSymm) :
    ∃ hA : A.IsHermitian, let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
      A = U * diagonal hA.eigenvalues * Uᵀ ∧ Uᵀ * U = 1 ∧ A.det = ∏ i, hA.eigenvalues i := by
  have hh : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact h
  refine ⟨hh, ?_, ?_, ?_⟩
  · simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id] using!
      hh.spectral_theorem
  · rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  · simpa using hh.det_eq_prod_eigenvalues

theorem smooth_sqrt {x : ℝ} (h : x ≠ 0) : ContDiffAt ℝ ∞ Real.sqrt x :=
  Real.contDiffAt_sqrt h

theorem binomial_sums (n : ℕ) :
    n.choose 0 = 1 ∧ n.choose 1 = n ∧
    (∑ b ∈ Finset.range (n+1), n.choose b) = 2 ^ n ∧
    (∑ i ∈ Finset.range (n+1), (i+1).choose 1) = (n+2).choose 2 :=
  ⟨Nat.choose_zero_right n, Nat.choose_one_right n, Nat.sum_range_choose n,
    Nat.sum_range_add_choose n 1⟩

end Curvature.Elliptic
