import Curvature.Weighted.ExteriorMetric.Pointwise
import Curvature.Harmonic.Finish.Density

/-!
# Quadratic-form control from the exterior norm

Lemma `st:fm208-1:exterior-metric`. The pointwise estimate uses the
Euclidean length of the Cartesian entries. The same coefficient gives
an upper bound on the full end and both comparisons on the far end.
-/

open scoped ContDiff Real Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.ExteriorMetric

open RicciCoordinates (Mat)

variable {R A : ℝ} {y : X} {H : X → Mat 3}

/-- Pick the Cartesian entries of the difference from the Euclidean metric. -/
def deviation (H : X → Mat 3) (y : X) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun ij => H y ij.1 ij.2 - if ij.1 = ij.2 then 1 else 0

theorem norm_deviation (H : X → Mat 3) (y : X) :
    ‖deviation H y‖ = ‖H y - 1‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_norm_sq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [deviation, WithLp.ofLp_toLp, Matrix.sub_apply, Matrix.one_apply]

theorem quadratic {G : Mat 3} (hA : 0 ≤ A) (he : ‖G - 1‖ ≤ A / √(weight y)) (v : X) :
    |v.ofLp ⬝ᵥ (G - 1) *ᵥ v.ofLp| ≤ A / √(weight y) * ‖v‖ ^ 2 ∧
    v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ (1 + A) * ‖v‖ ^ 2 ∧
    (2 + 4 * A ^ 2 ≤ ‖y‖ →
      (1/2:ℝ) * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ 2 * ‖v‖ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.sub_mulVec, dotProduct_sub]
    exact Harmonic.Flatten.quadratic_error he v
  · have hh := he.trans (div_le_self hA (Real.one_le_sqrt.mpr (weight_ge_one y)))
    exact (Harmonic.Finish.close_bounds hh v).2
  · intro hy
    have hh : A / √(weight y) ≤ 1 / 2 := by
      have hw : 2 * A ≤ √(weight y) :=
        Real.le_sqrt_of_sq_le (by linarith [hy.trans (norm_le_weight y)])
      exact (div_le_iff₀ (Real.sqrt_pos.mpr (weight_pos y))).mpr (by linarith)
    obtain ⟨hl, hu⟩ := Harmonic.Finish.close_bounds (he.trans hh) v
    constructor <;> linarith [sq_nonneg ‖v‖]

/-- The Cartesian metric difference is only measured on the original exterior. -/
theorem metric_bounds (hR : 1 ≤ R) (hf : ContDiffOn ℝ ∞ (deviation H) (exterior R))
    (hm : MemWeighted (exterior R) 2 (-1/2) (deviation H)) (hy : y ∈ exterior R) (v : X) :
    let a := constant * (weightedNorm (exterior R) 2 (-1/2) (deviation H)).toReal
    |v.ofLp ⬝ᵥ (H y - 1) *ᵥ v.ofLp| ≤ a / √(weight y) * ‖v‖ ^ 2 ∧
    v.ofLp ⬝ᵥ H y *ᵥ v.ofLp ≤ (1 + a) * ‖v‖ ^ 2 ∧
    (2 + 4 * a ^ 2 ≤ ‖y‖ →
      (1/2:ℝ) * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ H y *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ H y *ᵥ v.ofLp ≤ 2 * ‖v‖ ^ 2) := by
  have he := pointwise hR hf hm hy
  rw [norm_deviation] at he
  exact quadratic (mul_nonneg constant_pos.le ENNReal.toReal_nonneg) he v

end Curvature.Weighted.ExteriorMetric
