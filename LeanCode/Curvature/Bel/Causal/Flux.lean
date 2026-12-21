import Curvature.Bel.Q.Frame
import Curvature.DivCurl.Components.Norm

/-!
# Euclidean bounds for the flux and stress matrices

Proposition 19.16 (`sc:bel:causal`), part (a). Each column contributes
twice a three-dimensional cross product to the flux. The Gram identity
and Cauchy–Schwarz bound any linear functional on this sum.
-/

noncomputable section

namespace Curvature.Bel
open DivCurl WeylArray

theorem energy_eq (A D : Block) :
    energy A D = blockNorm A ^ 2 + blockNorm D ^ 2 := by
  rw [blockNorm_sq,blockNorm_sq]; rfl

theorem energy_nonneg (A D : Block) : 0 ≤ energy A D := by
  rw [energy_eq]; positivity

theorem stress_bound (A D : Block) : blockNorm (stress A D) ≤ energy A D := by
  rw [stress,energy_eq]
  exact (blockNorm_add _ _).trans (add_le_add (blockNorm_square A) (blockNorm_square D))

private def cross3 (u v : Spatial → ℝ) (i : Spatial) : ℝ :=
  u (barL i) * v (barR i) - u (barR i) * v (barL i)

private theorem cross3_sq (u v : Spatial → ℝ) :
    arrayNorm (cross3 u v) ^ 2 =
      (arrayNorm u)^2 * (arrayNorm v)^2 - (∑ i, u i * v i)^2 := by
  simp only [arrayNorm_sq,Fin.sum_univ_three,cross3]
  ring!

theorem dot_bound (x y : Spatial → ℝ) :
    |∑ i, x i * y i| ≤ arrayNorm x * arrayNorm y := by
  apply le_of_sq_le_sq _ (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
  rw [sq_abs,mul_pow,arrayNorm_sq,arrayNorm_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem cross3_bound (x u v : Spatial → ℝ) :
    2 * |∑ i, x i * cross3 u v i| ≤ arrayNorm x * (arrayNorm u ^ 2 + arrayNorm v ^ 2) := by
  have hc : arrayNorm (cross3 u v) ≤ arrayNorm u * arrayNorm v := by
    apply le_of_sq_le_sq _ (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
    rw [cross3_sq,mul_pow]
    exact sub_le_self _ (sq_nonneg _)
  have he : 2 * arrayNorm (cross3 u v) ≤ arrayNorm u ^ 2 + arrayNorm v ^ 2 := by
    linarith only [hc,sq_nonneg (arrayNorm u - arrayNorm v)]
  nlinarith only [mul_le_mul_of_nonneg_right he (arrayNorm_nonneg x),dot_bound x (cross3 u v)]

theorem dot_flux (x : Spatial → ℝ) (A D : Block) :
    |∑ i, x i * flux A D i| ≤ arrayNorm x * energy A D := by
  let u (r i : Spatial) := A i r
  let v (r i : Spatial) := D i r
  have he (i : Spatial) : flux A D i = 2 * ∑ r, cross3 (u r) (v r) i :=
    flux_cyclic A D i
  have hu : energy A D = ∑ r, (arrayNorm (u r) ^ 2 + arrayNorm (v r) ^ 2) := by
    simp only [energy,blockLengthSq,arrayNorm_sq,u,v,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
  simp_rw [he,mul_left_comm (x _) (2:ℝ),Finset.mul_sum]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  rw [hu,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [← Finset.mul_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact cross3_bound x _ _

theorem flux_bound (A D : Block) : arrayNorm (flux A D) ≤ energy A D := by
  rcases (arrayNorm_nonneg (flux A D)).eq_or_lt with h|h
  · rw [← h]; exact energy_nonneg _ _
  apply le_of_mul_le_mul_left _ h
  rw [← sq,arrayNorm_sq]
  simp only [sq]
  exact (le_abs_self _).trans (dot_flux (flux A D) A D)

end Curvature.Bel
