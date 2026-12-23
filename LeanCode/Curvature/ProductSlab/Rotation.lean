import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The norm of a skew rotation

Lemma `st:fm156-1:rotation-norm`. For a skew matrix the pairing `z · Bv` is half the sum of
`Bᵢⱼ (zᵢvⱼ - zⱼvᵢ)` over all pairs. The finite Cauchy–Schwarz inequality and Lagrange's identity
bound it by the square sum of the entries above the diagonal, with no factor from the dimension.
-/

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.ProductSlab

variable {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}

/-- The square sum of the entries above the diagonal. -/
def upperSum (B : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, if i < j then B i j ^ 2 else 0

theorem upperSum_nonneg (B : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ upperSum B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem skew_entry (hB : Bᵀ = -B) (i j : Fin d) : B j i = -B i j :=
  congrFun (congrFun hB i) j

/-- Each entry above the diagonal is counted twice in the full square sum. -/
theorem upperSum_double (hB : Bᵀ = -B) : ∑ i, ∑ j, B i j ^ 2 = 2 * upperSum B := by
  let f (i j : Fin d) := if i < j then B i j ^ 2 else 0
  have he (i j : Fin d) : B i j ^ 2 = f i j + f j i := by
    have h := skew_entry hB i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [f,hij,hij.not_gt]
    · have hx : B i i = 0 := by linarith
      simp [f,hx]
    · simp [f,hji,hji.not_gt,h]
  simp only [he,Finset.sum_add_distrib,two_mul]
  exact congrArg (upperSum B + ·) Finset.sum_comm

/-- Lagrange's identity, summed over all ordered pairs. -/
theorem lagrange_pairs (z v : Fin d → ℝ) :
    ∑ i, ∑ j, (z i * v j - z j * v i) ^ 2 =
      2 * ((∑ i, z i ^ 2) * (∑ i, v i ^ 2) - (∑ i, z i * v i) ^ 2) := by
  have h₁ (i j : Fin d) : (z i * v j - z j * v i) ^ 2 =
      z i ^ 2 * v j ^ 2 + v i ^ 2 * z j ^ 2 - 2 * ((z i * v i) * (z j * v j)) := by ring
  simp only [h₁,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  ring

/-- The pairing of a skew matrix, with the defect of Cauchy–Schwarz for the two vectors. -/
theorem skew_pairing_sq (hB : Bᵀ = -B) (z v : Fin d → ℝ) :
    (∑ i, ∑ j, z i * B i j * v j) ^ 2 ≤
      upperSum B * ((∑ i, z i ^ 2) * (∑ i, v i ^ 2) - (∑ i, z i * v i) ^ 2) := by
  have h₁ : ∑ i, ∑ j, z i * B i j * v j = -∑ i, ∑ j, z j * B i j * v i := by
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [skew_entry hB i j]; ring
  have h₂ : 2 * ∑ i, ∑ j, z i * B i j * v j = ∑ i, ∑ j, B i j * (z i * v j - z j * v i) := by
    rw [two_mul]
    nth_rw 2 [h₁]
    rw [← sub_eq_add_neg,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₃ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
    (fun p => B p.1 p.2) (fun p => z p.1 * v p.2 - z p.2 * v p.1)
  simp only [Fintype.sum_prod_type] at h₃
  rw [← h₂,upperSum_double hB,lagrange_pairs] at h₃
  linarith

/-- The bilinear bound with Euclidean lengths of the two vectors. -/
theorem skew_pairing (hB : Bᵀ = -B) (z v : Fin d → ℝ) :
    |∑ i, ∑ j, z i * B i j * v j| ≤
      √(upperSum B) * √(∑ i, z i ^ 2) * √(∑ i, v i ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (upperSum_nonneg B),
    ← Real.sqrt_mul (mul_nonneg (upperSum_nonneg B) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  refine Real.sqrt_le_sqrt ((skew_pairing_sq hB z v).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (upperSum_nonneg B)

/-- **Lemma** `st:fm156-1:rotation-norm`. The Euclidean operator norm of a real skew matrix is at
most the square root of the square sum above its diagonal, in every dimension including zero. -/
theorem rotation_norm (hB : Bᵀ = -B) : ‖B‖ ≤ √(∑ i, ∑ j, if i < j then B i j ^ 2 else 0) := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  set w : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanCLM (𝕜 := ℝ) B v with hw
  have hi (i : Fin d) : w i = ∑ j, B i j * v j := by
    rw [hw]
    rfl
  have h := skew_pairing hB w.ofLp v.ofLp
  have he : ∑ i, ∑ j, w i * B i j * v j = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_assoc,← Finset.mul_sum,← hi]
    ring
  rw [he,← EuclideanSpace.real_norm_sq_eq,← EuclideanSpace.real_norm_sq_eq,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),abs_of_nonneg (sq_nonneg _)] at h
  change ‖w‖ ≤ √(upperSum B) * ‖v‖
  rcases (norm_nonneg w).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    positivity
  · exact le_of_mul_le_mul_right (by nlinarith) h₀

end Curvature.ProductSlab
