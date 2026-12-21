import Curvature.Restart.WeightedData.Continuity.Exterior

/-!
# Removing the outer annular cutoff

Exhausting by integer outer radii gives the global bound, then
the two-time estimate at every larger inner radius. No integrability
of the terminal fields on the full exterior is used in this step.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

variable {R Λ L C : ℝ} {g k g' k' : X → Mat}

theorem outer_bound (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (hR : 1 ≤ R) (hL : R+1 ≤ L)
    (h : ∀ P : ℕ, 2*L < P →
      Integrable (density g k (multiplier L P)) (vol (exterior R)) ∧
      energy R g k (multiplier L P) ≤ C) :
    outer (2*L) (Wsq g k) ≤ ENNReal.ofReal (Λ ^ 3) * ENNReal.ofReal C := by
  refine exhaust (fun P hP => ?_)
  exact (annulus_le hg hR hL hP (h P hP).1).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (h P hP).2) _)

theorem outer_change (hg : RicciCoordinates.Comparable (exterior R) Λ g)
    (hg' : RicciCoordinates.Comparable (exterior R) Λ g')
    (hR : 1 ≤ R) (hL : R+1 ≤ L) (s t : ℝ)
    (h : ∀ P : ℕ, 2*L < P →
      Integrable (density g k (multiplier L P)) (vol (exterior R)) ∧
      Integrable (density g' k' (multiplier L P)) (vol (exterior R)) ∧
      energy R g k (multiplier L P) - energy R g' k' (multiplier L P) ≤ C * |t-s|) :
    outer (2*L) (Wsq g k) ≤ ENNReal.ofReal (Λ ^ 6) * outer L (Wsq g' k') +
      (ENNReal.ofReal (Λ ^ 3) * ENNReal.ofReal C) * ENNReal.ofReal |t-s| := by
  have hp := zero_lt_one.trans_le hg.lower
  refine exhaust (fun P hP => ?_)
  obtain ⟨hi,hj,hle⟩ := h P hP
  refine (annulus_le hg hR hL hP hi).trans ?_
  have he := (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp hle)).trans ENNReal.ofReal_add_le
  rw [ENNReal.ofReal_mul' (abs_nonneg _)] at he
  refine (mul_le_mul_right
    (he.trans (add_le_add (energy_le hg' hR hL hj) le_rfl)) (ENNReal.ofReal (Λ ^ 3))).trans_eq ?_
  rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul (by positivity),← pow_add,mul_assoc (ENNReal.ofReal (Λ ^ 3))]

end Curvature.Restart.Exterior.Continuity
