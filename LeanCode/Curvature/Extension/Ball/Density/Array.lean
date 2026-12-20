import Curvature.Extension.Ball.Density.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Norms of ordered derivative arrays

The composition estimate follows by expanding the target in an
orthonormal basis. After taking adjoints the source change of variables
acts on one vector at a time. This avoids any dimension loss in the two
first-order slots of the Hessian.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

def row (v : Fin d → E) : Gradient d E := WithLp.toLp 2 v

def block (v : Fin d → Fin d → E) : Hessian d E := row (fun i ↦ row (v i))

theorem row_sq (v : Fin d → E) : ‖row v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := gradient_norm_sq _

theorem block_sq (v : Fin d → Fin d → E) : ‖block v‖ ^ 2 = ∑ i, ∑ j, ‖v i j‖ ^ 2 := by
  simp only [block, row_sq]

theorem block_flip (v : Fin d → Fin d → E) :
    ‖block (fun i j ↦ v j i)‖ = ‖block v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [block_sq, block_sq, Finset.sum_comm])

theorem block_le {C : ℝ} (hC : 0 ≤ C) (v : Fin d → Fin d → E)
    (h : ∀ i j, ‖v i j‖ ≤ C) : ‖block v‖ ≤ d * C := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [block_sq]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, C ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (h i j) _
    _ = _ := by simp; ring

section Normed
variable [NormedSpace ℝ E]

theorem row_smul (v : Fin d → ℝ) (u : E) :
    ‖row (fun i ↦ v i • u)‖ = ‖row v‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [row_sq, norm_smul, mul_pow, Finset.sum_mul]

theorem block_smul (v : Fin d → Fin d → ℝ) (u : E) :
    ‖block (fun i j ↦ v i j • u)‖ = ‖block v‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [block_sq, norm_smul, mul_pow, Finset.sum_mul]

theorem block_product (v : Fin d → ℝ) (u : Fin d → E) :
    ‖block (fun i j ↦ v i • u j)‖ = ‖row v‖ * ‖row u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [block_sq, row_sq, norm_smul, mul_pow, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem norm_apply_le_first (A : Domain d →L[ℝ] E) (x : Domain d) :
    ‖A x‖ ≤ ‖first A‖ * ‖x‖ := by
  have he : A x = ∑ i, x i • A (axis i) := by
    conv_lhs => rw [← sum_coord_axis x, map_sum]
    simp only [map_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  change Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖first A i‖ ^ 2) = _
  rw [← gradient_norm_sq (first A), ← gradient_norm_sq x, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), mul_comm]

end Normed

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem hs_adjoint [CompleteSpace E] (A : Domain d →L[ℝ] E)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    (∑ i, ‖A (axis i)‖ ^ 2) = ∑ j, ‖A.adjoint (b j)‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  simp_rw [← b.sum_sq_norm_inner_right (A _), ← e.sum_sq_norm_inner_left (A.adjoint _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [e, axis]

theorem sum_comp_le (A : Domain d →L[ℝ] E) {L : Domain d →L[ℝ] Domain d} (h : ‖L‖ ≤ 2) :
    (∑ i, ‖A (L (axis i))‖ ^ 2) ≤ 4 * ∑ i, ‖A (axis i)‖ ^ 2 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let b := stdOrthonormalBasis ℝ E
  change (∑ i, ‖(A.comp L) (axis i)‖ ^ 2) ≤ _
  rw [hs_adjoint _ b, hs_adjoint _ b, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  have hb : ‖L.adjoint‖ ≤ 2 := (ContinuousLinearMap.adjoint.norm_map L).trans_le h
  exact (pow_le_pow_left₀ (norm_nonneg _) (L.adjoint.le_of_opNorm_le hb (A.adjoint (b i))) 2).trans_eq
    (by ring)

theorem first_comp_le (A : Domain d →L[ℝ] E) {L : Domain d →L[ℝ] Domain d} (h : ‖L‖ ≤ 2) :
    ‖first (A.comp L)‖ ≤ 2 * ‖first A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, gradient_norm_sq, gradient_norm_sq]
  norm_num
  exact sum_comp_le A h

theorem second_comp_le (T : Domain d →L[ℝ] Domain d →L[ℝ] E)
    {L : Domain d →L[ℝ] Domain d} (h : ‖L‖ ≤ 2) :
    ‖block (fun i j ↦ T (L (axis i)) (L (axis j)))‖ ≤ 4 * ‖second T‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  change _ ≤ (4 * ‖block (fun i j ↦ T (axis i) (axis j))‖) ^ 2
  rw [block_sq, mul_pow, block_sq]
  calc
    _ ≤ ∑ i, 4 * ∑ j, ‖T (L (axis i)) (axis j)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ sum_comp_le (T (L (axis i))) h
    _ = 4 * ∑ j, ∑ i, ‖T (L (axis i)) (axis j)‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 4 * ∑ j, 4 * ∑ i, ‖T (axis i) (axis j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
        sum_comp_le (T.flip (axis j)) h) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, sq]

end Curvature.Extension.Ball.Density
