import Curvature.Wave.LeviCivita.Density
import Curvature.Wave.LeviCivita.Products

/-!
# Coordinate divergence and Hessian trace

Lemma 18.13(4)–(5) (`st:wave:levi-civita`). The auxiliary divergence
identity uses only first partials at the specified point. In particular
it applies to the gradient of a twice continuously differentiable scalar.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ} (M : CoordinateMetric d) {p : Point d}
    {J : Point d → Vec (d+1)} {φ : Point d → ℝ}

theorem divergence_expansion (hp : p ∈ M.domain.carrier) (J : Point d → Vec (d+1)) :
    M.divergence J p = (∑ i, M.domain.derivative i J p i) +
      ∑ i, (M.Γ p i).trace * J p i := by
  simp only [divergence,vectorD,Pi.add_apply,Finset.sum_add_distrib,trace,diag_apply,
    mulVec_apply_eq_sum,Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [M.torsion_free hp j i j]

theorem divergence_of_partials (hp : p ∈ M.domain.carrier)
    (h : ∀ i, ∃ V, M.domain.HasPartial i J V p) :
    M.divergence J p = M.densityDivergence J p := by
  have H (i : Fin (d+1)) : M.domain.HasPartial i J (M.domain.derivative i J p) p := by
    obtain ⟨_,hi⟩ := h i
    rwa [hi.eq hp]
  have he (i : Fin (d+1)) := ((M.density_has hp i).mul ((H i).entry i)).eq hp
  apply mul_left_cancel₀ (density_pos (M.lorentz p hp)).ne'
  rw [M.divergence_expansion hp,densityDivergence,mul_inv_cancel_left₀ (density_pos (M.lorentz p hp)).ne',
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [he]; ring

theorem divergence_eq (hp : p ∈ M.domain.carrier) (h : M.domain.HasOrder 1 J) :
    M.divergence J p = M.densityDivergence J p :=
  M.divergence_of_partials hp fun i => ⟨_,h.has hp i⟩

theorem divergence_gradient (hp : p ∈ M.domain.carrier) (h : M.domain.HasOrder 2 φ) :
    M.divergence (M.gradient φ) p = M.scalarBox φ p :=
  M.divergence_of_partials hp fun i => ⟨_,gradient_has h hp i⟩

theorem hessian_trace (hp : p ∈ M.domain.carrier) (h : M.domain.HasOrder 2 φ) :
    (∑ i, ∑ j, (M.g p)⁻¹ i j * M.hessian φ p i j) = M.scalarBox φ p := by
  rw [← M.divergence_gradient hp h,divergence]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(gradient_has h hp i).eq hp]
  rfl

theorem scalarBox_apply (φ : Point d → ℝ) (p : Point d) :
    M.scalarBox φ p = (ρ (M.g p))⁻¹ * ∑ i, M.domain.derivative i
      (fun q => ∑ j, (ρ (M.g q) * (M.g q)⁻¹ i j) * M.domain.derivative j φ q) p := by
  simp only [scalarBox,densityDivergence,gradient,raise,mulVec_apply_eq_sum,differential,
    Finset.mul_sum,mul_assoc]

end Curvature.Wave.CoordinateMetric
