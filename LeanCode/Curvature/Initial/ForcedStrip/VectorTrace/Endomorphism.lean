import Curvature.Initial.ForcedStrip.VectorTrace.Basic

/-!
# Cartesian length of the endomorphism term

For Proposition 49.20 (`st:initial-angular:vector-trace-prop`) convert a
mixed tensor from the metric frame before using it as a matrix on the
graph columns. The norm on the right includes both metric slots.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace

open Parabolic.Graph (Field Ambient)
open Norms (dual change change_le change_change change_one frame_bounds)
open Continuity (invRoot)

variable {CL ε : ℝ} {g k : Field}

private def slots : Fin 3 × Fin 3 ≃ Slot 1 1 where
  toFun i := (![i.1],![i.2])
  invFun I := (I.1 0,I.2 0)
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun i => by fin_cases i; rfl)
    (funext fun i => by fin_cases i; rfl)

private theorem component_sum (A : AmbientTensor 1 1) :
    ∑ i, |A i| ≤ 3 * ‖A‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have he : Fintype.card (Slot 1 1) = 9 := by rw [← Fintype.card_congr slots]; decide
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Slot 1 1 => (1:ℝ)) (fun i => |A i|)
  norm_num [he] at h ⊢
  exact h

theorem endo_le (H : S1 CL ε g k) (x : Ambient) (B : AmbientTensor 1 1) (v : Ambient) :
    ‖endo B v‖ ≤ 36 * Norms.length (g x) B * ‖v‖ := by
  obtain ⟨ha,hb,h₁,h₂⟩ := frame_bounds H x
  have he (i j : Fin 3) : |B (![i],![j])| ≤ 12 * Norms.length (g x) B := by
    have hh := (change_le hb ha (change (dual (g x)) (invRoot (g x)) B) (![i],![j])).trans
      (mul_le_mul_of_nonneg_left (component_sum _) (by norm_num))
    rw [change_change,h₁,h₂,change_one] at hh
    exact hh.trans_eq (by unfold Norms.length; ring)
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (by norm_num)
    (Norms.length_nonneg _ _)) (norm_nonneg _))
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq]
  refine le_trans (b := ∑ _ : Fin 3,
    (∑ _ : Fin 3, (12 * Norms.length (g x) B)^2) * ∑ j, v j ^ 2) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => B (![i],![j])) (fun j => v j)
    refine h.trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_)
      (by positivity))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

end Curvature.Initial.ForcedStrip.VectorTrace
