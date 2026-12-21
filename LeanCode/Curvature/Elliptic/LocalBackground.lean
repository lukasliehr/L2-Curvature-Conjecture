import Curvature.Elliptic.LocalBackground.Green
import Curvature.Analysis.MatrixEstimates

/-!
# Local elliptic background and the density-weighted inverse

`st:fd007-1:metric-matrix`. The spectral bounds give the determinant
and the inverse quadratic form. To estimate the operator norm directly,
apply the lower bound for G to its inverse image of the input vector.
-/

open Matrix
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.LocalBackground

variable {G : Matrix (Fin 3) (Fin 3) ℝ} {a b : ℝ}

private theorem inverse_bound (ha : 0 < a) (hu : IsUnit G.det)
    (h : ∀ v : EuclideanSpace ℝ (Fin 3), a * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖euclideanOperator G⁻¹ v‖ ≤ a⁻¹ * ‖v‖ := by
  let w := euclideanOperator G⁻¹ v
  have he : G.toEuclideanLin w = v := by
    change euclideanOperator G (euclideanOperator G⁻¹ v) = v
    rw [← euclideanOperator_mul, Matrix.mul_nonsing_inv G hu, euclideanOperator_one]
  have hw := h w
  rw [matrix_form_inner, he] at hw
  change ‖w‖ ≤ _
  rcases (norm_nonneg w).eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  rw [le_inv_mul_iff₀ ha]
  exact (mul_le_mul_iff_right₀ hp).mp
    ((show ‖w‖ * (a * ‖w‖) = a * ‖w‖^2 by ring).trans_le
      (hw.trans (real_inner_le_norm w v)))

/-- The density, the quadratic form comparison and the operator bound
all use the same unaltered constants a and b. -/
theorem metric_matrix (hs : G.IsSymm) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ v : EuclideanSpace ℝ (Fin 3),
      a * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ b * ‖v‖ ^ 2) :
    let ρ := Real.sqrt G.det
    let A := ρ • G⁻¹
    a ^ (3/2:ℝ) ≤ ρ ∧ ρ ≤ b ^ (3/2:ℝ) ∧
    (∀ v : EuclideanSpace ℝ (Fin 3),
      (a ^ (3/2:ℝ) / b) * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ (b ^ (3/2:ℝ) / a) * ‖v‖ ^ 2) ∧
    ‖euclideanOperator A‖ ≤ b ^ (3/2:ℝ) / a := by
  intro ρ A
  have hb := ha.trans_le hab
  obtain ⟨-,⟨hl,hu⟩,hi⟩ := positive_matrix_bounds hs ha hab h
  have hd := isUnit_iff_ne_zero.mpr ((pow_pos ha 3).trans_le hl).ne'
  have he {t : ℝ} (ht : 0 < t) : t ^ (3/2:ℝ) = Real.sqrt (t ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul ht.le]
    norm_num
  have h₁ : a ^ (3/2:ℝ) ≤ ρ := (he ha).trans_le (Real.sqrt_le_sqrt hl)
  have h₂ : ρ ≤ b ^ (3/2:ℝ) := (Real.sqrt_le_sqrt hu).trans_eq (he hb).symm
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  refine ⟨h₁,h₂,fun v => ?_, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  · rw [show A = ρ • G⁻¹ from rfl,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
      div_eq_mul_inv,div_eq_mul_inv (b ^ (3/2:ℝ)) a, mul_assoc (a ^ (3/2:ℝ)),mul_assoc (b ^ (3/2:ℝ))]
    exact ⟨mul_le_mul h₁ (hi v).1 (by positivity) hρ,
      mul_le_mul h₂ (hi v).2 ((show 0 ≤ b⁻¹ * ‖v‖^2 by positivity).trans (hi v).1) (by positivity)⟩
  · have hm : euclideanOperator A v = ρ • euclideanOperator G⁻¹ v := by
      rw [euclideanOperator_apply,show A = ρ • G⁻¹ from rfl,Matrix.smul_mulVec]
      rfl
    rw [hm,norm_smul,Real.norm_of_nonneg hρ,div_eq_mul_inv,mul_assoc]
    exact mul_le_mul h₂ (inverse_bound ha hd (fun v => (h v).1) v) (norm_nonneg _) (by positivity)

end Curvature.Elliptic.LocalBackground
