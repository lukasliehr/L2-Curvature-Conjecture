import Curvature.Wave.ReductionCoefficients.Schur

/-!
# Positivity of the spatial coefficient

Lemma 18.11(1)–(3) (`st:wave:coefficients`). Complete the square in the
original metric and apply Cauchy–Schwarz in the positive spatial metric.
The loss in the lower bound is the exact shift factor.
-/

open Matrix
open scoped Matrix Real
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ} {G : Mat (d+1)}

private theorem time_row (v : Vec (d+1)) :
    (G *ᵥ v) 0 = G 0 0 * v 0 + row G ⬝ᵥ Fin.tail v := Fin.sum_univ_succ _

private theorem space_rows (hG : Lorentz G) (v : Vec (d+1)) :
    Fin.tail (G *ᵥ v) = v 0 • row G + spatial G *ᵥ Fin.tail v := by
  funext i
  change (∑ j, G i.succ j * v j) = v 0 * G 0 i.succ + _
  rw [Fin.sum_univ_succ,hG.symm.apply 0 i.succ,mul_comm (v 0)]
  rfl

/-- The lapse-shift expression evaluated on two arbitrary vectors. -/
theorem metric_split (hG : Lorentz G) (hS : Spacelike G) (u v : Vec (d+1)) :
    u ⬝ᵥ G *ᵥ v =
      -(n G ^ 2) * u 0 * v 0 +
      (Fin.tail u + u 0 • β G) ⬝ᵥ spatial G *ᵥ (Fin.tail v + v 0 • β G) := by
  have he : u ⬝ᵥ G *ᵥ v = u 0 * (G *ᵥ v) 0 + Fin.tail u ⬝ᵥ Fin.tail (G *ᵥ v) :=
    Fin.sum_univ_succ _
  rw [he,time_row,space_rows hG,mulVec_add,mulVec_smul,shift_lower hS,lapse_sq hG hS,
    shiftSq,shift_lower hS]
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  rw [dotProduct_mulVec (β G) (spatial G) (Fin.tail v),shift_lower_left hG hS]
  ring

theorem density_pos (hG : Lorentz G) : 0 < ρ G :=
  Real.sqrt_pos.mpr (abs_pos.mpr hG.det_neg.ne)

theorem a_eq (hG : Lorentz G) (hS : Spacelike G) : a G = ρ G * (n G ^ 2)⁻¹ := by
  rw [a,inverse_time hG hS,neg_mul_neg]

theorem a_pos (hG : Lorentz G) (hS : Spacelike G) : 0 < a G := by
  rw [a_eq hG hS]
  exact mul_pos (density_pos hG) (inv_pos.mpr (sq_pos_of_pos (lapse_pos hG hS)))

/-- Cauchy–Schwarz without changing the existing vector norm instance. -/
private theorem metric_cs {H : Mat d} (h : H.PosDef) (u v : Vec d) :
    (u ⬝ᵥ H *ᵥ v) ^ 2 ≤ (u ⬝ᵥ H *ᵥ u) * (v ⬝ᵥ H *ᵥ v) := by
  by_cases hu : u = 0
  · simp [hu]
  let r := u ⬝ᵥ H *ᵥ u
  let t := u ⬝ᵥ H *ᵥ v
  have hr : 0 < r := by simpa only [star_trivial] using h.dotProduct_mulVec_pos hu
  have hs : v ⬝ᵥ H *ᵥ u = t := by
    rw [dotProduct_comm,← (Matrix.isHermitian_iff_isSymm.mp h.isHermitian).eq,
      mulVec_transpose,← dotProduct_mulVec]
  have hh := h.posSemidef.dotProduct_mulVec_nonneg (r • v - t • u)
  simp only [star_trivial,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul] at hh
  rw [hs] at hh
  apply le_of_mul_le_mul_left _ hr
  unfold t r at *
  linarith

theorem shift_bound (hS : Spacelike G) (ξ : Vec d) :
    (β G ⬝ᵥ ξ) ^ 2 ≤ shiftSq G * (ξ ⬝ᵥ (spatial G)⁻¹ *ᵥ ξ) := by
  have H := metric_cs hS (β G) ((spatial G)⁻¹ *ᵥ ξ)
  rw [mulVec_mulVec,(spatial G).mul_nonsing_inv ((spatial G).isUnit_iff_isUnit_det.mp hS.isUnit),
    one_mulVec,dotProduct_comm ((spatial G)⁻¹ *ᵥ ξ) ξ] at H
  exact H

theorem c_form (hG : Lorentz G) (hS : Spacelike G) (ξ : Vec d) :
    ξ ⬝ᵥ c G *ᵥ ξ = ρ G *
      (ξ ⬝ᵥ (spatial G)⁻¹ *ᵥ ξ - (n G ^ 2)⁻¹ * (β G ⬝ᵥ ξ) ^ 2) := by
  rw [c,inverse_spatial hG hS,smul_mulVec,dotProduct_smul,smul_eq_mul,sub_mulVec,
    dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,vecMulVec_mulVec,
    dotProduct_smul,op_smul_eq_mul,dotProduct_comm ξ (β G),sq (β G ⬝ᵥ ξ)]

theorem c_lower (hG : Lorentz G) (hS : Spacelike G) (ξ : Vec d) :
    ρ G * (1 - (n G ^ 2)⁻¹ * shiftSq G) * (ξ ⬝ᵥ (spatial G)⁻¹ *ᵥ ξ) ≤
      ξ ⬝ᵥ c G *ᵥ ξ := by
  rw [c_form hG hS,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (density_pos hG).le
  rw [sub_mul,one_mul,mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (shift_bound hS ξ)
    (inv_nonneg.mpr (sq_nonneg _))) _

theorem factor_pos (hG : Lorentz G) (hS : Spacelike G) (hT : Timelike G) :
    0 < 1 - (n G ^ 2)⁻¹ * shiftSq G := by
  rw [sub_pos,inv_mul_lt_iff₀ (sq_pos_of_pos (lapse_pos hG hS)),mul_one,lapse_sq hG hS]
  unfold Timelike at hT
  linarith

theorem c_symm (hG : Lorentz G) : (c G).IsSymm := by
  rw [Matrix.IsSymm,c,Matrix.transpose_smul]
  exact congrArg (ρ G • ·) (hG.symm.inv.submatrix Fin.succ).eq

theorem c_pos (hG : Lorentz G) (hS : Spacelike G) (hT : Timelike G) :
    (c G).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (c_symm hG)) fun ξ hξ => ?_
  rw [star_trivial]
  exact (mul_pos (mul_pos (density_pos hG) (factor_pos hG hS hT))
    (show 0 < ξ ⬝ᵥ (spatial G)⁻¹ *ᵥ ξ by
      simpa only [star_trivial] using hS.inv.dotProduct_mulVec_pos hξ)).trans_le
        (c_lower hG hS ξ)

end Curvature.Wave.CoordinateMetric
