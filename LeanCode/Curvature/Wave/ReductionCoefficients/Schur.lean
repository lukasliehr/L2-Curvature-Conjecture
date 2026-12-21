import Curvature.Wave.CoordinateMetric

/-!
# The lapse, shift and inverse of the coordinate metric

Lemma 18.11(1)–(2) (`st:wave:coefficients`). Subtract the shift
combination of spatial rows from the time row. Multiplying that
new row by the inverse gives the entire inverse time row. This
calculation needs spacelike slices but no sign on the time vector.
-/

open Matrix Set
open scoped Matrix Real
noncomputable section

namespace Curvature.Wave.CoordinateMetric
open Symmetric

variable {d : ℕ} {G : Mat (d+1)}

theorem Lorentz.det_neg (hG : Lorentz G) : G.det < 0 := by
  let L := (Matrix.isHermitian_iff_isSymm.mpr hG.symm).eigenvalues
  obtain ⟨i,hi⟩ : ∃ i, {j | L j < 0} = {i} := Set.ncard_eq_one.mp hG.one_negative
  have hn : L i < 0 := show i ∈ {j | L j < 0} by rw [hi]; exact mem_singleton _
  have hp : ∀ j ∈ Finset.univ.erase i, 0 < L j := by
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    have h : ¬ L j < 0 := fun h => hne (mem_singleton_iff.mp
      (hi ▸ (show j ∈ {k | L k < 0} from h)))
    exact lt_of_le_of_ne (le_of_not_gt h) (inverse_eigenbasis hG.symm hG.unit j).1.symm
  have he : G.det = ∏ j, L j := (Matrix.isHermitian_iff_isSymm.mpr hG.symm).det_eq_prod_eigenvalues
  rw [he,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_neg_of_neg_of_pos hn (Finset.prod_pos hp)

theorem shift_lower (hS : Spacelike G) : spatial G *ᵥ β G = row G := by
  rw [β,mulVec_mulVec,mul_nonsing_inv _ ((spatial G).isUnit_iff_isUnit_det.mp hS.isUnit),
    one_mulVec]

theorem shift_lower_left (hG : Lorentz G) (hS : Spacelike G) :
    β G ᵥ* spatial G = row G := by
  rw [← mulVec_transpose,(show (spatial G).IsSymm from hG.symm.submatrix Fin.succ).eq]
  exact shift_lower hS

theorem shiftSq_nonneg (hS : Spacelike G) : 0 ≤ shiftSq G := by
  simpa only [shiftSq,star_trivial] using hS.posSemidef.dotProduct_mulVec_nonneg (β G)

private def normalRow (G : Mat (d+1)) : Vec (d+1) := Fin.cons 1 (-β G)

private theorem row_subtract (j : Fin (d+1)) :
    (normalRow G ᵥ* G) j = G 0 j - ∑ i, β G i * G i.succ j := by
  rw [vecMul,dotProduct,Fin.sum_univ_succ]
  change 1 * G 0 j + (∑ i, -β G i * G i.succ j) = _
  rw [one_mul,sub_eq_add_neg]
  simp only [neg_mul,Finset.sum_neg_distrib]

private theorem normal_zero (hG : Lorentz G) (hS : Spacelike G) :
    (normalRow G ᵥ* G) 0 = -(shiftSq G - G 0 0) := by
  rw [row_subtract,shiftSq,shift_lower hS,neg_sub]
  exact congrArg (G 0 0 - ·) (Finset.sum_congr rfl fun i _ =>
    congrArg (β G i * ·) (hG.symm.apply 0 i.succ))

private theorem normal_succ (hG : Lorentz G) (hS : Spacelike G) (j : Fin d) :
    (normalRow G ᵥ* G) j.succ = 0 := by
  rw [row_subtract,sub_eq_zero]
  exact (congrFun (shift_lower_left hG hS) j).symm

theorem determinant_schur (hG : Lorentz G) (hS : Spacelike G) :
    G.det = -(shiftSq G - G 0 0) * (spatial G).det := by
  let M := G.updateRow 0 (normalRow G ᵥ* G)
  have he : M.det = G.det := by
    have h : normalRow G ᵥ* G = ∑ k, normalRow G k • G k := by
      funext j
      rw [Finset.sum_apply]
      rfl
    unfold M
    rw [h,det_updateRow_sum]
    exact one_smul ℝ _
  have h₀ : M 0 = normalRow G ᵥ* G := Matrix.updateRow_self ..
  have hm : M.submatrix Fin.succ (0 : Fin (d+1)).succAbove = spatial G := by
    ext i j
    simp [M,spatial,Matrix.updateRow_apply]
  rw [← he,Matrix.det_succ_row_zero,Fin.sum_univ_succ,hm,h₀,normal_zero hG hS]
  simp only [normal_succ hG hS,Fin.val_zero,pow_zero,one_mul,mul_zero,zero_mul,Finset.sum_const_zero,
    add_zero]

theorem lapseSq_pos (hG : Lorentz G) (hS : Spacelike G) : 0 < shiftSq G - G 0 0 := by
  have h := hG.det_neg
  rw [determinant_schur hG hS,neg_mul,neg_lt_zero] at h
  exact pos_of_mul_pos_left h hS.det_pos.le

theorem lapse_pos (hG : Lorentz G) (hS : Spacelike G) : 0 < n G :=
  Real.sqrt_pos.mpr (lapseSq_pos hG hS)

theorem lapse_sq (hG : Lorentz G) (hS : Spacelike G) : n G ^ 2 = shiftSq G - G 0 0 :=
  Real.sq_sqrt (lapseSq_pos hG hS).le

theorem determinant (hG : Lorentz G) (hS : Spacelike G) :
    G.det = -(n G ^ 2) * (spatial G).det := by
  rw [lapse_sq hG hS,determinant_schur hG hS]

theorem density (hG : Lorentz G) (hS : Spacelike G) :
    ρ G = n G * √(spatial G).det := by
  rw [ρ,abs_of_neg hG.det_neg,determinant hG hS,neg_mul,neg_neg,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (lapse_pos hG hS).le]

theorem timelike_iff (hG : Lorentz G) (hS : Spacelike G) :
    Timelike G ↔ √(shiftSq G) < n G := by
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (lapse_pos hG hS).le,
    Real.sq_sqrt (shiftSq_nonneg hS),lapse_sq hG hS,Timelike]
  constructor <;> intro h <;> linarith

private theorem inverse_row (hG : Lorentz G) (hS : Spacelike G) (j : Fin (d+1)) :
    G⁻¹ 0 j = -(n G ^ 2)⁻¹ * normalRow G j := by
  have he : normalRow G ᵥ* G ᵥ* G⁻¹ = normalRow G := by
    rw [vecMul_vecMul,G.mul_nonsing_inv (G.isUnit_iff_isUnit_det.mp hG.unit),vecMul_one]
  have h := congrFun he j
  change (∑ i, (normalRow G ᵥ* G) i * G⁻¹ i j) = _ at h
  rw [Fin.sum_univ_succ,normal_zero hG hS,← lapse_sq hG hS] at h
  simp only [normal_succ hG hS,zero_mul,Finset.sum_const_zero,add_zero] at h
  rw [← h]
  have hn := (lapse_pos hG hS).ne'
  field_simp

theorem inverse_time (hG : Lorentz G) (hS : Spacelike G) :
    G⁻¹ 0 0 = -(n G ^ 2)⁻¹ := by rw [inverse_row hG hS]; exact mul_one _

theorem inverse_mixed (hG : Lorentz G) (hS : Spacelike G) (i : Fin d) :
    G⁻¹ 0 i.succ = (n G ^ 2)⁻¹ * β G i := by
  rw [inverse_row hG hS]
  exact neg_mul_neg _ _

theorem inverse_spatial (hG : Lorentz G) (hS : Spacelike G) :
    spatial G⁻¹ = (spatial G)⁻¹ - (n G ^ 2)⁻¹ • vecMulVec (β G) (β G) := by
  have h : spatial G * spatial G⁻¹ = 1 - vecMulVec (row G) (row G⁻¹) := by
    ext i j
    have H := congrArg (fun A : Mat (d+1) => A i.succ j.succ)
      (G.mul_nonsing_inv (G.isUnit_iff_isUnit_det.mp hG.unit))
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Fin.succ_inj,
      hG.symm.apply 0 i.succ] at H
    rw [Matrix.sub_apply,Matrix.one_apply,vecMulVec_apply]
    exact eq_sub_of_add_eq' H
  calc
    _ = (spatial G)⁻¹ * (spatial G * spatial G⁻¹) := by
      rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
        ((spatial G).isUnit_iff_isUnit_det.mp hS.isUnit),Matrix.one_mul]
    _ = _ := by
      rw [h,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_vecMulVec]
      congr 1
      ext i j
      rw [vecMulVec_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
      change β G i * G⁻¹ 0 j.succ = _
      rw [inverse_mixed hG hS]
      ring

end Curvature.Wave.CoordinateMetric
