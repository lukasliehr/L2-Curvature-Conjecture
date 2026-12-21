import Curvature.DivCurl.Components.Norm
import Curvature.Algebra.ThreeDimensional

/-!
# Comparing the two contractions of a three-dimensional array

Lemma 53.4 (`st:fm067-1:ricci-norm`). Sort the two skew
pairs independently. This calculation needs no exchange symmetry.
-/

open scoped Real
noncomputable section

namespace Curvature.Initial.RicciNorm
open DivCurl (spatialNorm blockNorm spatialNorm_sq blockNorm_sq spatialNorm_nonneg blockNorm_nonneg)

variable {R : FourArray Spatial}

def diagonal (R : FourArray Spatial) := R 0 1 0 1 + R 0 2 0 2 + R 1 2 1 2

def reduced (R : FourArray Spatial) :=
  (R 0 1 0 1)^2 + (R 0 1 0 2)^2 + (R 0 1 1 2)^2 +
  (R 0 2 0 1)^2 + (R 0 2 0 2)^2 + (R 0 2 1 2)^2 +
  (R 1 2 0 1)^2 + (R 1 2 0 2)^2 + (R 1 2 1 2)^2

private theorem skew_sum (f : Spatial → Spatial → ℝ)
    (h : ∀ i j, f i j = -f j i) :
    (∑ i, ∑ j, (f i j)^2) = 2 * ((f 0 1)^2 + (f 0 2)^2 + (f 1 2)^2) := by
  have hd (i) : f i i = 0 := by linarith only [h i i]
  simp only [Fin.sum_univ_three,hd,h 1 0,h 2 0,h 2 1]
  ring

theorem full (h : PairSkew R) : spatialNorm R ^ 2 = 4 * reduced R := by
  have hs (i j) := skew_sum (R i j) (h.second i j)
  have he (k l) := skew_sum (fun i j => R i j k l) (fun i j => h.first i j k l)
  rw [spatialNorm_sq]
  simp only [hs,← Finset.mul_sum,Finset.sum_add_distrib,he,reduced]
  ring

theorem contracted (h : PairSkew R) :
    blockNorm (spatialRicci R) ^ 2 = diagonal R ^ 2 + reduced R := by
  rw [blockNorm_sq]
  simp only [spatialRicci,Matrix.of_apply,Fin.sum_univ_three,h.first_diag,h.second_diag,
    h.first 1 0,h.first 2 0,h.first 2 1,h.second _ _ 1 0,h.second _ _ 2 0,h.second _ _ 2 1,
    diagonal,reduced]
  ring

theorem diagonal_le (R : FourArray Spatial) : diagonal R ^ 2 ≤ 3 * reduced R := by
  unfold diagonal reduced
  linarith only [sq_nonneg (R 0 1 0 1 - R 0 2 0 2),sq_nonneg (R 0 1 0 1 - R 1 2 1 2),
    sq_nonneg (R 0 2 0 2 - R 1 2 1 2),sq_nonneg (R 0 1 0 2),sq_nonneg (R 0 1 1 2),
    sq_nonneg (R 0 2 0 1),sq_nonneg (R 0 2 1 2),sq_nonneg (R 1 2 0 1),sq_nonneg (R 1 2 0 2)]

theorem compare (h : PairSkew R) :
    blockNorm (spatialRicci R) ≤ spatialNorm R ∧
    spatialNorm R ≤ 2 * blockNorm (spatialRicci R) := by
  constructor
  · apply le_of_sq_le_sq _ (spatialNorm_nonneg _)
    rw [full h,contracted h]
    linarith only [diagonal_le R]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (blockNorm_nonneg _))
  rw [mul_pow,full h,contracted h]
  linarith only [sq_nonneg (diagonal R)]

end Curvature.Initial.RicciNorm
