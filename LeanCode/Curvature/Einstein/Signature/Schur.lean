import Curvature.Einstein.Signature.Blocks
import Mathlib.Algebra.Order.Star.Real

/-!
# The two Schur complements

The scalar complement of the spatial block is negative. Eliminating
the time entry instead gives a positive definite spatial complement.
Solving both right-hand sides identifies the corresponding blocks of
the original matrix without an assumption about either block of z.

See `st:einstein-a:regions`.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

def timeSchur (w : Mat 4) : ℝ :=
  w 0 0 - row w ⬝ᵥ (spatial w)⁻¹ *ᵥ row w

def schur (w : Mat 4) : Mat 3 :=
  spatial w + (-(w 0 0))⁻¹ • Matrix.vecMulVec (row w) (row w)

def shear (u : Vec 3) : Mat 4 := block 1 0 u 1

@[simp] theorem shear_mul (u v : Vec 3) : shear u * shear v = shear (u+v) := by
  simp [shear,block_mul]

theorem shear_unit (u : Vec 3) : IsUnit (shear u) :=
  IsUnit.of_mul_eq_one (shear (-u)) (by rw [shear_mul,add_neg_cancel,shear,block_one])

variable {w z : Mat 4}

theorem timeSchur_le (hW : (spatial w).PosDef) : timeSchur w ≤ w 0 0 := by
  have h := hW.inv.posSemidef.dotProduct_mulVec_nonneg (row w)
  rw [star_trivial] at h
  exact sub_le_self _ h

theorem timeSchur_neg (h₀ : w 0 0 < 0) (hW : (spatial w).PosDef) : timeSchur w < 0 :=
  (timeSchur_le hW).trans_lt h₀

theorem schur_positive (h₀ : w 0 0 < 0) (hW : (spatial w).PosDef) : (schur w).PosDef := by
  have hp := Matrix.posSemidef_vecMulVec_self_star (row w)
  rw [star_trivial] at hp
  exact hW.add_posSemidef (hp.smul (inv_nonneg.mpr (neg_nonneg.mpr h₀.le)))

/-- The triangular congruence with negative scalar first. -/
theorem timeSchur_diagonal (hw : w.IsSymm) (hW : (spatial w).PosDef) :
    let C := shear (-((spatial w)⁻¹ *ᵥ row w))
    Cᵀ * w * C = block (timeSchur w) 0 0 (spatial w) := by
  let v := (spatial w)⁻¹ *ᵥ row w
  have hv : spatial w *ᵥ v = row w := by
    rw [show v = (spatial w)⁻¹ *ᵥ row w from rfl,Matrix.mulVec_mulVec,
      (spatial w).mul_nonsing_inv ((spatial w).isUnit_iff_isUnit_det.mp hW.isUnit),one_mulVec]
  have hv' : v ᵥ* spatial w = row w := by rw [← mulVec_transpose,(spatial_symm hw).eq,hv]
  change (shear (-v))ᵀ * w * shear (-v) = _
  conv_lhs => rw [← block_eq hw]
  rw [Matrix.mul_assoc,shear,block_transpose,block_mul]
  simp [block_mul,mulVec_neg,neg_vecMul,hv,hv',timeSchur,sub_eq_add_neg]
  rfl

/-- The time row and the spatial row with pure time right-hand side. -/
theorem inverse_time_entry (hz : z.IsSymm) (hu : IsUnit z) (hW : (spatial z⁻¹).PosDef) :
    z 0 0 = (timeSchur z⁻¹)⁻¹ := by
  have he := solve hz hu 1 0
  rw [split_mulVec hz] at he
  simp only [dotProduct_zero,mul_one,add_zero,one_smul,mulVec_zero,prepend_zero,
    show ∀ a (v : Vec 3), Fin.tail (prepend a v) = v from fun _ _ => rfl] at he
  obtain ⟨h₁,h₂⟩ := he
  have h₃ := congrArg (fun x => (spatial z⁻¹)⁻¹ *ᵥ x) h₂
  rw [mulVec_add,mulVec_smul,mulVec_mulVec,
    (spatial z⁻¹).nonsing_inv_mul ((spatial z⁻¹).isUnit_iff_isUnit_det.mp hW.isUnit),
    one_mulVec,mulVec_zero] at h₃
  rw [eq_neg_of_add_eq_zero_right h₃,dotProduct_neg,dotProduct_smul,smul_eq_mul] at h₁
  apply eq_inv_of_mul_eq_one_left
  rw [timeSchur]
  linear_combination h₁

theorem schur_mulVec (w : Mat 4) (x : Vec 3) :
    schur w *ᵥ x = spatial w *ᵥ x + ((-(w 0 0))⁻¹ * (row w ⬝ᵥ x)) • row w := by
  rw [schur,add_mulVec,smul_mulVec,vecMulVec_mulVec]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,op_smul_eq_mul]
  ring

/-- Elimination of the time component for arbitrary right-hand side. -/
theorem inverse_spatial_action (hz : z.IsSymm) (hu : IsUnit z) (h₀ : z⁻¹ 0 0 < 0)
    (hW : (spatial z⁻¹).PosDef) (r : ℝ) (y : Vec 3) :
    Fin.tail (z *ᵥ prepend r y) =
      (schur z⁻¹)⁻¹ *ᵥ (y + ((-(z⁻¹ 0 0))⁻¹ * r) • row z⁻¹) := by
  have hs := (schur_positive h₀ hW).isUnit
  apply (mulVec_injective_iff_isUnit.mpr hs)
  rw [mulVec_mulVec,(schur z⁻¹).mul_nonsing_inv ((schur z⁻¹).isUnit_iff_isUnit_det.mp hs),
    one_mulVec,schur_mulVec]
  obtain ⟨ha,hb⟩ := solve hz hu r y
  let v := z *ᵥ prepend r y
  have he : (-(z⁻¹ 0 0))⁻¹ * (row z⁻¹ ⬝ᵥ Fin.tail v) = v 0 + (-(z⁻¹ 0 0))⁻¹ * r := by
    have hn := h₀.ne
    field_simp
    linear_combination -ha
  change spatial z⁻¹ *ᵥ Fin.tail v + _ = _
  rw [he,add_smul,← add_assoc,add_comm (spatial z⁻¹ *ᵥ Fin.tail v),hb]

theorem inverse_spatial_block (hz : z.IsSymm) (hu : IsUnit z) (h₀ : z⁻¹ 0 0 < 0)
    (hW : (spatial z⁻¹).PosDef) : spatial z = (schur z⁻¹)⁻¹ := by
  apply Matrix.mulVec_injective
  funext y
  have H := inverse_spatial_action hz hu h₀ hW 0 y
  simp only [split_mulVec hz,zero_smul,zero_add,mul_zero,add_zero] at H
  exact H

end Curvature.Einstein
