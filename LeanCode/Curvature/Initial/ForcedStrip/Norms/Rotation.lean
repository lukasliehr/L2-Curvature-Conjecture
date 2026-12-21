import Curvature.Initial.ForcedStrip.Norms.Comparison
import Curvature.Initial.ForcedStrip.Norms.Fourier
import Curvature.Initial.Local.Rotation.Basic

/-!
# Constant Cartesian rotations in the horizontal Fourier scale

Item (S4) of `st:initial-angular:setting`. A fixed orthogonal
change has the same array of coefficients on the upper and lower
slots. Apply it directly to the complex Sobolev classes, so the
comparison also covers distributions of negative order.
-/

open Filter MeasureTheory Matrix Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Norms
open RicciCoordinates (Mat)
open Sobolev (axis)
variable {r t : ℕ} {ρ : ℝ} {Q : Mat 3}

def rotate (Q : Mat 3) (u : Slot r t → Horizontal ρ) (i : Slot r t) : Horizontal ρ :=
  ∑ j, (matrix r t Q Q i j : ℂ) • u j

theorem rotate_comp (P Q : Mat 3) (u : Slot r t → Horizontal ρ) :
    rotate P (rotate Q u) = rotate (P*Q) u := by
  funext i
  simp only [rotate,matrix_mul,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,
    Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

theorem rotate_inverse (hQ : Qᵀ*Q = 1) (u : Slot r t → Horizontal ρ) :
    rotate Qᵀ (rotate Q u) = u := by
  rw [rotate_comp,hQ]
  funext i
  simp [rotate,matrix_one,Matrix.one_apply]

theorem orthogonal_entry (hQ : Qᵀ*Q = 1) (i j : Fin 3) : |Q i j| ≤ 1 := by
  have he : euclideanOperator Q (axis j) i = Q i j := by simp [euclideanOperator_apply,axis]
  rw [← he]
  refine (PiLp.norm_apply_le (euclideanOperator Q (axis j)) i).trans ?_
  rw [Local.norm_map hQ]
  simp [axis]

theorem rotate_bound (hQ : Qᵀ*Q = 1) (u : Slot r t → Horizontal ρ) :
    ∑ i, ‖rotate Q u i‖ ≤ count r t * ∑ i, ‖u i‖ := by
  have hb (i : Slot r t) : ‖rotate Q u i‖ ≤ ∑ j, ‖u j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      simpa only [one_pow] using matrix_le (orthogonal_entry hQ) (orthogonal_entry hQ) i j)
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i).trans_eq (by simp [count])

theorem rotation (hQ : Qᵀ*Q = 1) (u : Slot r t → Horizontal ρ) :
    (∑ i, ‖rotate Q u i‖) ≤ count r t * ∑ i, ‖u i‖ ∧
    (∑ i, ‖u i‖) ≤ count r t * ∑ i, ‖rotate Q u i‖ := by
  refine ⟨rotate_bound hQ u,?_⟩
  have hi : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hQ
  simpa only [rotate_inverse hQ] using rotate_bound hi (rotate Q u)

end Curvature.Initial.ForcedStrip.Norms
