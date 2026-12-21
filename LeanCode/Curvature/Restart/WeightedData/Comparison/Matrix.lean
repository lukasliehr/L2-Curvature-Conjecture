import Curvature.Restart.WeightedData.Comparison.Kronecker
import Curvature.Restart.WeightedExterior.Basic

/-!
# Coercivity on two covariant slots

The complete ordered array is used, without symmetry assumptions.
This comparison applies to both the lapse source and each labelled
slice of the differentiated second form.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Kronecker
noncomputable section

namespace Curvature.Restart.Exterior

variable {R Λ : ℝ} {g : X → Mat} {x : X}

theorem Comparison.inverse (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (hx : x ∈ exterior R) : Comparison.Bounds (g x)⁻¹ Λ⁻¹ Λ := by
  have hp := zero_lt_one.trans_le hg.lower
  refine Comparison.of_quad (hg.symmetric x hx).inv (inv_pos.mpr hp).le hp.le ?_
  intro v
  have h := (positive_matrix_bounds (hg.symmetric x hx) (inv_pos.mpr hp)
    ((inv_le_one_of_one_le₀ hg.lower).trans hg.lower) (hg.bounds x hx)).2.2
    (WithLp.toLp 2 v)
  rw [inv_inv,EuclideanSpace.real_norm_sq_eq] at h
  exact h

theorem matrix_bounds (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (hx : x ∈ exterior R) (P : Idx → Idx → ℝ) :
    let q := ∑ i, ∑ j, ∑ r, ∑ t, (g x)⁻¹ i r * (g x)⁻¹ j t * P i j * P r t
    Λ⁻¹ ^ 2 * (∑ i, ∑ j, P i j ^ 2) ≤ q ∧ q ≤ Λ ^ 2 * (∑ i, ∑ j, P i j ^ 2) := by
  have hi := Comparison.inverse hg hx
  have h := (hi.product hi).quad (fun z => P z.1 z.2)
  simpa only [Comparison.contract,Fintype.sum_prod_type,kronecker_apply,sq] using h

theorem matrix_lower (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (hx : x ∈ exterior R) (P : Idx → Idx → ℝ) :
    Λ⁻¹ ^ 2 * (∑ i, ∑ j, P i j ^ 2) ≤
      ∑ i, ∑ j, ∑ r, ∑ t, (g x)⁻¹ i r * (g x)⁻¹ j t * P i j * P r t :=
  (matrix_bounds hg hx P).1

end Curvature.Restart.Exterior
