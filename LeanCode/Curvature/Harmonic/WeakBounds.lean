import Curvature.Harmonic.WeakMetric
import Curvature.Geometry.RicciPolynomial

/-!
# Pointwise estimates in a uniformly comparable metric

The Hessian has its derivative slots first. All sums use the full
ordered array, including both off-diagonal entries.
-/

open Filter MeasureTheory Metric Set Finset TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates
variable {Ω : Region₃} {Λ : ℝ} {g : X 3 → Mat 3} {x : X 3}

theorem Comparable.inverse_estimate (h : Comparable Ω Λ g) (hx : x ∈ Ω) :
    ‖(g x)⁻¹‖ ≤ Real.sqrt 3 * Λ := by
  have hp := zero_lt_one.trans_le h.lower
  have hi := inv_pos.mpr hp
  obtain ⟨⟨e, l, hl, -, -, he⟩,_⟩ := positive_matrix_bounds (h.symmetric x hx) hi
    ((inv_le_one_of_one_le₀ h.lower).trans h.lower) (h.bounds x hx)
  have he' (j : Fin 3) : ‖euclideanOperator (g x)⁻¹ (e j)‖ ≤ Λ := by
    have hu : euclideanOperator (g x)⁻¹ (e j) = (l j)⁻¹ • e j := by
      rw [euclideanOperator_apply, he]
      rfl
    have h₀ := hi.trans_le (hl j).1
    rw [hu,norm_smul,e.orthonormal.1 j,mul_one,Real.norm_of_nonneg (inv_pos.mpr h₀).le]
    simpa using (inv_le_inv₀ h₀ hi).mpr (hl j).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [matrix_basis_sum _ e,mul_pow, Real.sq_sqrt (by norm_num)]
  calc
    _ ≤ ∑ _ : Fin 3, Λ ^ 2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (he' i) _
    _ = _ := by simp

def hessianSize (K : Fin 3 → Jet 3) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ∑ a, ∑ b, (K a b i j)^2)

theorem principal_bound (B : Mat 3) (K : Fin 3 → Jet 3) :
    ‖(Matrix.of (principal B K) : Mat 3)‖ ≤ ‖B‖ * hessianSize K := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [frobenius_norm_sq, mul_pow, frobenius_norm_sq,
    Real.sq_sqrt (by positivity), Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa only [Matrix.of_apply, principal, Fintype.sum_prod_type] using
    Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 3 × Fin 3))
      (fun p => B p.1 p.2) (fun p => K p.1 p.2 i j)

theorem Comparable.principal_estimate (h : Comparable Ω Λ g) (hx : x ∈ Ω)
    (K : Fin 3 → Jet 3) :
    ‖(Matrix.of (principal (g x)⁻¹ K) : Mat 3)‖ ≤ Real.sqrt 3 * Λ * hessianSize K :=
  (principal_bound _ _).trans
    (mul_le_mul_of_nonneg_right (h.inverse_estimate hx) (Real.sqrt_nonneg _))

theorem Comparable.Q_cubed (h : Comparable Ω Λ g) (hx : x ∈ Ω) (H : Jet 3) :
    ‖Q (g x)⁻¹ H‖ ^ 3 ≤ C_Q ^ 3 * Λ ^ 6 * jetNorm H ^ 6 := by
  have hi := Q_inverse_bound H (inv_pos.mpr (zero_lt_one.trans_le h.lower))
    (h.positive x hx).det_pos.ne' (fun v => (h.bounds x hx v).1)
  rw [← inv_pow, inv_inv] at hi
  exact (pow_le_pow_left₀ (norm_nonneg _) hi 3).trans_eq (by ring)
end Curvature.RicciCoordinates
