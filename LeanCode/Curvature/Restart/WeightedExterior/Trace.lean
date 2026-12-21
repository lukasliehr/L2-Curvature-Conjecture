import Curvature.Restart.WeightedExterior.Parts
import Curvature.Restart.WeightedData.Comparison.Matrix

/-!
# Ellipticity and the coordinate trace of the lapse Hessian

The elliptic contraction uses all ordered Hessian entries.
The lapse equation controls its trace by the quadratic source.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def principal (g : X → Mat) (n : X → ℝ) (x : X) :=
  ∑ i, ∑ j, (g x)⁻¹ i j * N n i j x

theorem abs_three (f : Idx → ℝ) {a : ℝ} (h : ∀ i, |f i| ≤ a) :
    |∑ i, f i| ≤ 3*a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (s := Finset.univ) fun i _ => h i).trans_eq ?_)
  simp [Idx]

theorem ordered_N (n : X → ℝ) (x : X) :
    ‖D 2 n x‖ ^ 2 = ∑ i, ∑ j, N n i j x ^ 2 := by
  rw [D_sq,← (Fin.consEquiv (fun _ : Fin 2 => Idx)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin 1 => Idx)).sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,Real.norm_eq_abs,sq_abs]
  exact Finset.sum_congr rfl fun _ _ => rfl

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Slice
variable (h : Slice R Λ M g k n)
include h


theorem kNorm_bound (hx : x ∈ exterior R) : |kNormSq g k x| ≤ Λ ^ 2 * ‖k x‖ ^ 2 := by
  obtain ⟨hl,hu⟩ := matrix_bounds h.metric hx (k x)
  rw [frobenius_norm_sq]
  exact (abs_of_nonneg (le_trans (by positivity) hl)).trans_le hu

theorem principal_bound (hx : x ∈ exterior R) :
    |principal g n x| ≤ 42 * Λ^2 * (u g k x * (u g k x + v n x)) := by
  let f (i j : Idx) := (g x)⁻¹ i j * (∑ l, Γ g l i j x * part l n x)
  have he : principal g n x = n x * kNormSq g k x + ∑ i, ∑ j, f i j := by
    have hh := h.equation x hx
    simp only [nHess,mul_sub,Finset.sum_sub_distrib] at hh
    exact sub_eq_iff_eq_add.mp hh
  have ha := zero_le_one.trans h.metric.lower
  have h₀ : ∀ i j, |f i j| ≤ Λ * (3 * (3/2 * Λ * ‖D 1 g x‖ * v n x)) := by
    intro i j
    rw [show f i j = _ from rfl,abs_mul]
    refine mul_le_mul (h.inv_le hx i j) (abs_three _ fun l => ?_) (abs_nonneg _) ha
    rw [abs_mul]
    exact mul_le_mul (h.gamma_le hx l i j) (by rw [← Real.norm_eq_abs]; exact part_le n x l)
      (abs_nonneg _) (by positivity)
  have hn : |n x| ≤ 1 := (abs_of_pos (h.range x hx).1).trans_le (h.range x hx).2
  rw [he]
  have hb : |n x * kNormSq g k x| ≤ Λ ^ 2 * ‖k x‖ ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hn).trans (h.kNorm_bound hx)
  refine (abs_add_le ..).trans ((add_le_add hb (abs_three _ fun i => abs_three _ (h₀ i))).trans ?_)
  unfold u v
  rw [← sub_nonneg]
  ring_nf
  positivity

end Slice
end Curvature.Restart.Exterior
