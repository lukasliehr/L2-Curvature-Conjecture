import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric tails on the integers

Lemma 23.14 (`st:fd025-1:dyadic-tails`). Each reindexing keeps the
endpoint term, regardless of the sign of the endpoint.
-/

open Filter Set
noncomputable section

namespace Curvature.Sharp

def descending (l : ℤ) : ℕ ≃ ↥(Iic l) where
  toFun n := ⟨l-n,sub_le_self _ (Int.natCast_nonneg _)⟩
  invFun k := (l-k.val).toNat
  left_inv n := by simp
  right_inv k := Subtype.ext (by
    change l - ((l - k.val).toNat : ℤ) = k.val
    have := show k.val ≤ l from k.property
    omega)

def ascending (l : ℤ) : ℕ ≃ ↥(Ici l) where
  toFun n := ⟨l+n,le_add_of_nonneg_right (Int.natCast_nonneg _)⟩
  invFun k := (k.val-l).toNat
  left_inv n := by simp
  right_inv k := Subtype.ext (by
    change l + ((k.val - l).toNat : ℤ) = k.val
    have := show l ≤ k.val from k.property
    omega)

theorem dyadic_tails {h : ℝ} (hh : 0 < h) (l : ℤ) :
    HasSum (fun k : Iic l => (2:ℝ)^(h*k.val)) (2^(h*l)/(1-2^(-h))) ∧
    HasSum (fun k : Ici l => (2:ℝ)^(-h*k.val)) (2^(-h*l)/(1-2^(-h))) := by
  have hr : (2:ℝ)^(-h) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hh)
  have he := hasSum_geometric_of_lt_one (by positivity) hr
  constructor
  · rw [← (descending l).hasSum_iff,div_eq_mul_inv]
    refine (he.mul_left ((2:ℝ)^(h*l))).congr_fun fun n => ?_
    change (2:ℝ)^(h*((l-n : ℤ) : ℝ)) = _
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
    push_cast
    ring_nf
  · rw [← (ascending l).hasSum_iff,div_eq_mul_inv]
    refine (he.mul_left ((2:ℝ)^(-h*l))).congr_fun fun n => ?_
    change (2:ℝ)^(-h*((l+n : ℤ) : ℝ)) = _
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
    push_cast
    ring_nf

end Curvature.Sharp
