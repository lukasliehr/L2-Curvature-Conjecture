import Curvature.Tensor.Derivative.Slots

/-!
# Differentiating the first inserted vector

The first lower slot contributes a matrix action on the inserted vector.
All other connection terms stay on the remaining slots. This is the
correction needed in the second derivative of an arbitrary tensor.
-/

open Finset Function

noncomputable section

namespace Curvature.Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ℕ}

def plug (y : ι → ℝ) (W : Entries ι r (s + 1)) : Entries ι r s :=
  Matrix.of fun I J => ∑ a, y a * W I (Fin.cons a J)

omit [DecidableEq ι] in
theorem plug_add_left (v w : ι → ℝ) (W : Entries ι r (s + 1)) :
    plug (v + w) W = plug v W + plug w W := by
  ext
  simp [plug, add_mul, sum_add_distrib]

omit [DecidableEq ι] in
theorem plug_add_right (v : ι → ℝ) (W D : Entries ι r (s + 1)) :
    plug v (W + D) = plug v W + plug v D := by
  ext
  simp [plug, mul_add, sum_add_distrib]

omit [DecidableEq ι] in
theorem plug_sub_right (v : ι → ℝ) (W D : Entries ι r (s + 1)) :
    plug v (W - D) = plug v W - plug v D := by
  ext
  simp [plug, mul_sub, sum_sub_distrib]

theorem plug_upper (y : ι → ℝ) (W : Entries ι r (s + 1)) (A : Matrix ι ι ℝ) :
    plug y (infinitesimal r A * W) = infinitesimal r A * plug y W := by
  ext I J
  simp only [plug, Matrix.of_apply, Matrix.mul_apply, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem plug_lower (y : ι → ℝ) (W : Entries ι r (s + 1)) (A : Matrix ι ι ℝ) :
    plug y (W * infinitesimal (s + 1) A) =
      plug (A.mulVec y) W + plug y W * infinitesimal s A := by
  ext I J
  simp only [plug, Matrix.of_apply, lower_action, Matrix.add_apply, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update,
    mul_add, sum_add_distrib]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl
  · simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem covar_plug (Γ : Matrix ι ι ℝ) (y dy : ι → ℝ) (W D : Entries ι r (s + 1)) :
    covar Γ (plug y W) (plug dy W + plug y D) =
      plug (dy + Γ.mulVec y) W + plug y (covar Γ W D) := by
  rw [covar, covar, plug_add_left, plug_sub_right, plug_add_right, plug_upper, plug_lower]
  abel

end Curvature.Tensor
