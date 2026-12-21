import Curvature.Initial.SpatialBounds.Fields
import Curvature.Initial.EntireGraph.Metric
import Curvature.Parabolic.GraphCoefficients.Inverse

/-!
# Cartesian connection estimates for the ambient and induced metric

For `st:x3-067:connection-trace`, use the same component estimate
in dimensions three and two. No upper metric bound is needed here.
-/

open Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real
noncomputable section

namespace Curvature.Initial.ConnectionTrace

open Parabolic.Graph
open RicciCoordinates (Mat form grad)
open Sobolev (axis Domain)
open SpatialBounds (partialLength gammaChange gammaConnection induced Bγ)

variable {n : ℕ}

theorem sum_bound {u : Fin n → ℝ} {A : ℝ} (hu : ∀ i, |u i| ≤ A) :
    |∑ i, u i| ≤ (n:ℝ) * A := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hu i).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem square_sum {u : Fin n → ℝ} {A : ℝ} (hu : ∀ i, |u i| ≤ A) :
    ∑ i, u i ^ 2 ≤ (n:ℝ) * A ^ 2 := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hu i) 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem sum₂ {u : Fin 2 → ℝ} {A : ℝ} (hu : ∀ i, u i ≤ A) :
    ∑ i, u i ≤ 2 * A := by rw [Fin.sum_univ_two]; linarith [hu 0,hu 1]

theorem matrix_entry (A : Mat n) (i j : Fin n) : |A i j| ≤ ‖euclideanOperator A‖ := by
  rw [← RicciCoordinates.form_axis A i j]
  simpa only [Sobolev.norm_axis,mul_one] using! form_bound A (axis i) (axis j)

theorem inv_bound {A : Mat n} (hp : A.PosDef)
    (hl : ∀ v, 1/2 * ‖v‖^2 ≤ form A v v) : ‖euclideanOperator A⁻¹‖ ≤ 2 :=
  (op_inverse hp (by norm_num : (0:ℝ) < 1/2) hl).trans_eq (by norm_num)

theorem Γ_bound (g : Domain n → Mat n) (x : Domain n) (hp : (g x).PosDef)
    (hl : ∀ v, 1/2 * ‖v‖^2 ≤ form (g x) v v) (k i j : Fin n) :
    |RicciCoordinates.Γ g k i j x| ≤ 3 * n * √(∑ a, ‖grad g x a‖^2) := by
  let A := √(∑ a, ‖grad g x a‖^2)
  have he (a b c : Fin n) : |grad g x a b c| ≤ A := by
    refine ((matrix_entry _ _ _).trans (opNorm_le_frobenius _)).trans (Real.le_sqrt_of_sq_le ?_)
    exact Finset.single_le_sum (f := fun l => ‖grad g x l‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have ht (l : Fin n) : |RicciCoordinates.L (grad g x) i j l| ≤ 3 * A := by
    unfold RicciCoordinates.L
    exact (abs_sub ..).trans ((add_le_add
      ((abs_add_le ..).trans (add_le_add (he i j l) (he j i l)))
      (he l i j)).trans_eq (by ring))
  have hh (l : Fin n) :
      |(g x)⁻¹ k l * RicciCoordinates.L (grad g x) i j l| ≤ 2 * (3 * A) := by
    rw [abs_mul]
    exact mul_le_mul ((matrix_entry _ _ _).trans (inv_bound hp hl)) (ht _) (abs_nonneg _)
      (by norm_num)
  rw [RicciCoordinates.Γ,RicciCoordinates.G,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left (sum_bound hh) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    (by unfold A; ring)

theorem matrix_sq {A : Mat 2} {B : ℝ} (h : ∀ i j, |A i j| ≤ B) :
    ‖A‖^2 ≤ 2 * (2 * B^2) := by
  rw [frobenius_norm_sq]
  exact sum₂ fun i => (square_sum (h i)).trans_eq (by norm_num)

end Curvature.Initial.ConnectionTrace
