import Curvature.Wave.CurrentIdentity.Stress

/-!
# Contracting the derivative of the scalar stress tensor

For `st:wave:current-identity`, symmetry of the Hessian cancels the last
two terms only after lowering and raising have been accounted for.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ}

private theorem variation_row {G : Mat (d+1)} (hG : Lorentz G)
    (A B : Vec (d+1)) (i j : Fin (d+1)) :
    (∑ k, G⁻¹ i k * stressVariation G A B k j) =
      (∑ k, G⁻¹ i k * B k) * A j +
        (G⁻¹ *ᵥ A) i * B j - (B ⬝ᵥ G⁻¹ *ᵥ A) * (1 : Mat (d+1)) i j := by
  have he : (1 : Mat (d+1)) i j = ∑ k, G⁻¹ i k * G k j := by
    rw [← hG.left,Matrix.mul_apply]
  rw [he,mulVec_apply_eq_sum G⁻¹ A i,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [stressVariation,Matrix.sub_apply,Matrix.add_apply,vecMulVec_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

private theorem variation_trace {G H : Mat (d+1)} (hG : Lorentz G) (hH : H.IsSymm)
    (A : Vec (d+1)) (j : Fin (d+1)) :
    (∑ i, ∑ k, G⁻¹ i k * stressVariation G A (H i) k j) =
      (∑ i, ∑ k, G⁻¹ i k * H i k) * A j := by
  have hc : (∑ i, (G⁻¹ *ᵥ A) i * H i j) = H j ⬝ᵥ G⁻¹ *ᵥ A := by
    rw [dotProduct_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [hH.apply j i]
  simp_rw [variation_row hG]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hc]
  simp [Matrix.one_apply]

variable (M : CoordinateMetric d) {p : Point d} {φ : Point d → ℝ}

theorem divergence_stress (hp : p ∈ M.domain.carrier) (h : M.domain.HasOrder 2 φ) :
    M.divergenceLower (M.Q φ) p = M.scalarBox φ p • M.differential φ p := by
  funext j
  have he (i) := (stress_has h hp i).eq hp
  simp only [divergenceLower,he,Pi.smul_apply,smul_eq_mul]
  rw [variation_trace (M.lorentz p hp) (M.hessian_symm h hp),M.hessian_trace hp h]

end Curvature.Wave.CoordinateMetric
