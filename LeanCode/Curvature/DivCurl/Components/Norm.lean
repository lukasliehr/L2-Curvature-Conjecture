import Curvature.Algebra.Components
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean array norms and contractions

For `st:fm206-1:contractions`, group the free slots into tuple types
and keep each contracted slot separate. The index types may be dependent
products. Permutations act through their induced equivalences on tuples.
-/

noncomputable section

open scoped Real

namespace Curvature.DivCurl

variable {I A J : Type*} [Fintype I] [Fintype A] [Fintype J]

/-- Euclidean norm of a real array in orthonormal coordinates. -/
def arrayNorm (P : I → ℝ) : ℝ := √(∑ i, P i ^ 2)

theorem arrayNorm_eq (P : I → ℝ) : arrayNorm P = ‖(WithLp.toLp 2 P : EuclideanSpace ℝ I)‖ := by
  simp [arrayNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs]

theorem arrayNorm_nonneg (P : I → ℝ) : 0 ≤ arrayNorm P := Real.sqrt_nonneg _

theorem arrayNorm_sq (P : I → ℝ) : arrayNorm P ^ 2 = ∑ i, P i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem arrayNorm_add (P Q : I → ℝ) : arrayNorm (P + Q) ≤ arrayNorm P + arrayNorm Q := by
  rw [arrayNorm_eq, arrayNorm_eq, arrayNorm_eq]
  exact norm_add_le (WithLp.toLp 2 P : EuclideanSpace ℝ I) (WithLp.toLp 2 Q)

/-- The single empty coordinate tuple gives the absolute value of a scalar. -/
theorem arrayNorm_scalar (c : ℝ) : arrayNorm (fun _ : Unit ↦ c) = |c| := by
  simp [arrayNorm, Real.sqrt_sq_eq_abs]

theorem arrayNorm_reindex (e : J ≃ I) (P : I → ℝ) : arrayNorm (P ∘ e) = arrayNorm P :=
  congrArg Real.sqrt (e.sum_comp fun i ↦ P i ^ 2)

theorem arrayNorm_product (P : I → ℝ) (Q : J → ℝ) :
    arrayNorm (fun a : I × J ↦ P a.1 * Q a.2) = arrayNorm P * arrayNorm Q := by
  rw [arrayNorm, arrayNorm, arrayNorm, ← Real.sqrt_mul
    (Finset.sum_nonneg (fun i _ ↦ sq_nonneg (P i)))]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum, mul_pow]

/-- A single common index is contracted, with arbitrary finite free indices. -/
theorem arrayNorm_contract (P : I × A → ℝ) (Q : A × J → ℝ) :
    arrayNorm (fun u : I × J ↦ ∑ a, P (u.1, a) * Q (a, u.2)) ≤ arrayNorm P * arrayNorm Q := by
  apply le_of_sq_le_sq _ (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
  rw [mul_pow, arrayNorm_sq, arrayNorm_sq, arrayNorm_sq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (∑ a, P (i, a) ^ 2) * (∑ a, Q (a, j) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        Finset.sum_mul_sq_le_sq_mul_sq _ (fun a ↦ P (i, a)) (fun a ↦ Q (a, j))
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [Finset.sum_comm (f := fun j a ↦ Q (a, j) ^ 2)]

/-- A trace across two slots of dimension three. -/
theorem arrayNorm_trace (P : I × A × A → ℝ) (hA : Fintype.card A = 3) :
    arrayNorm (fun i ↦ ∑ a, P (i, a, a)) ≤ √3 * arrayNorm P := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (arrayNorm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by norm_num), arrayNorm_sq, arrayNorm_sq,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : A ↦ (1 : ℝ))
    (fun a ↦ P (i, a, a))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, hA,
    Nat.cast_ofNat] at h
  rw [Fintype.sum_prod_type]
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by norm_num))
  exact Finset.single_le_sum (f := fun j ↦ P (i, a, j) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ a)

/-- Component norms used for `st:weighted-divcurl:components`. -/
def blockNorm (k : Block) : ℝ := √(∑ i, ∑ j, k i j ^ 2)

def threeNorm (C : ThreeArray Spatial) : ℝ := √(∑ i, ∑ j, ∑ l, C i j l ^ 2)

def spatialNorm (S : FourArray Spatial) : ℝ := √(∑ i, ∑ j, ∑ p, ∑ l, S i j p l ^ 2)

def spacetimeNorm (R : Components) : ℝ := √(∑ i, ∑ j, ∑ p, ∑ l, R i j p l ^ 2)

theorem blockNorm_nonneg (k : Block) : 0 ≤ blockNorm k := Real.sqrt_nonneg _

theorem threeNorm_nonneg (C : ThreeArray Spatial) : 0 ≤ threeNorm C := Real.sqrt_nonneg _

theorem spatialNorm_nonneg (S : FourArray Spatial) : 0 ≤ spatialNorm S := Real.sqrt_nonneg _

theorem spacetimeNorm_nonneg (R : Components) : 0 ≤ spacetimeNorm R := Real.sqrt_nonneg _

theorem blockNorm_sq (k : Block) : blockNorm k ^ 2 = ∑ i, ∑ j, k i j ^ 2 :=
  Real.sq_sqrt (by repeat' first | exact sq_nonneg _ | apply Finset.sum_nonneg; intro _ _)

theorem threeNorm_sq (C : ThreeArray Spatial) :
    threeNorm C ^ 2 = ∑ i, ∑ j, ∑ l, C i j l ^ 2 :=
  Real.sq_sqrt (by repeat' first | exact sq_nonneg _ | apply Finset.sum_nonneg; intro _ _)

theorem spatialNorm_sq (S : FourArray Spatial) :
    spatialNorm S ^ 2 = ∑ i, ∑ j, ∑ p, ∑ l, S i j p l ^ 2 :=
  Real.sq_sqrt (by repeat' first | exact sq_nonneg _ | apply Finset.sum_nonneg; intro _ _)

theorem spacetimeNorm_sq (R : Components) :
    spacetimeNorm R ^ 2 = ∑ i, ∑ j, ∑ p, ∑ l, R i j p l ^ 2 :=
  Real.sq_sqrt (by repeat' first | exact sq_nonneg _ | apply Finset.sum_nonneg; intro _ _)

theorem blockNorm_eq (k : Block) : blockNorm k = arrayNorm (fun p : Spatial × Spatial ↦ k p.1 p.2) := by
  simp only [blockNorm, arrayNorm, Fintype.sum_prod_type]

theorem blockNorm_add (k h : Block) : blockNorm (k + h) ≤ blockNorm k + blockNorm h := by
  simp only [blockNorm_eq]
  exact arrayNorm_add (fun p : Spatial × Spatial ↦ k p.1 p.2) (fun p ↦ h p.1 p.2)

theorem blockNorm_mul (k h : Block) : blockNorm (k * h) ≤ blockNorm k * blockNorm h := by
  simp only [blockNorm_eq, Matrix.mul_apply]
  exact arrayNorm_contract (fun p : Spatial × Spatial ↦ k p.1 p.2)
    (fun p : Spatial × Spatial ↦ h p.1 p.2)

theorem blockNorm_square (k : Block) : blockNorm (k * k) ≤ blockNorm k ^ 2 := by
  rw [sq]
  exact blockNorm_mul k k

end Curvature.DivCurl
