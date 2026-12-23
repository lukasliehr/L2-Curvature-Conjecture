import Curvature.LeafHessian.Data
import Curvature.ReferenceLapse.Differentiated.Flux

/-!
# The elliptic tolerances of the assembly

Lemma 137.35 (`st:ff208-1:elliptic`). Fix the Euclidean Hessian
constants first. One explicit number then serves as both tolerances.
It lies below the threshold of the flat inverse, the reciprocal of the
Hessian constants and the metric tolerance of the lapse estimates. All
of these are closed real constants, before any reference parameter.
-/

open Set
noncomputable section

namespace Curvature.Final
open Elliptic.Flat (margin margin_pos)
open LeafHessian (Tolerances)
open ReferenceLapse (Admissible Mₚ admissible chartTolerance chartTolerance_pos hessianExponents)

/-- The largest of the four Hessian constants `M_p = 1 + √3 C_p`. -/
def hessianMax : ℝ := max (max (Mₚ (3/2)) (Mₚ 2)) (max (Mₚ 3) (Mₚ (42/13)))

theorem hessianMax_ge {p : ℝ} (hp : p ∈ hessianExponents) : Mₚ p ≤ hessianMax := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem hessianMax_pos : 0 < hessianMax :=
  zero_lt_one.trans_le ((admissible 2 (by simp [hessianExponents])).1.trans
    (hessianMax_ge (by simp [hessianExponents])))

/-- The common value of `γ` and `β_ℓ`. -/
def tolerance : ℝ :=
  1/2 * min (min (1/10) margin) (min (2 * hessianMax)⁻¹ chartTolerance)

private theorem minimum_pos :
    0 < min (min (1/10) margin) (min (2 * hessianMax)⁻¹ chartTolerance) :=
  lt_min (lt_min (by norm_num) margin_pos)
    (lt_min (inv_pos.mpr (mul_pos two_pos hessianMax_pos)) chartTolerance_pos)

theorem tolerance_mem : tolerance ∈ Ioo (0:ℝ) (1/10) := by
  have h := minimum_pos
  have h₁ := (min_le_left (min (1/10) margin) (min (2 * hessianMax)⁻¹ chartTolerance)).trans
    (min_le_left _ _)
  constructor <;> unfold tolerance <;> linarith

theorem tolerance_le : tolerance ≤ margin ∧ tolerance ≤ (2 * hessianMax)⁻¹ ∧
    2 * tolerance ≤ chartTolerance := by
  have h := minimum_pos
  have h₁ := (min_le_left (min (1/10) margin) (min (2 * hessianMax)⁻¹ chartTolerance)).trans
    (min_le_right _ _)
  have h₂ := (min_le_right (min (1/10) margin) (min (2 * hessianMax)⁻¹ chartTolerance)).trans
    (min_le_left _ _)
  have h₃ := (min_le_right (min (1/10) margin) (min (2 * hessianMax)⁻¹ chartTolerance)).trans
    (min_le_right _ _)
  refine ⟨?_,?_,?_⟩ <;> unfold tolerance <;> linarith

/-- The explicit constants satisfy every test. -/
theorem tolerance_spec : Tolerances Mₚ tolerance tolerance ∧
    tolerance / (1 - tolerance) ≤ chartTolerance := by
  obtain ⟨h₁,h₂,h₃⟩ := tolerance_le
  have hm := tolerance_mem
  have hp : 0 < Mₚ 2 := zero_lt_one.trans_le (admissible 2 (by simp [hessianExponents])).1
  refine ⟨⟨admissible,hm,hm,le_min h₁ (h₂.trans (inv_anti₀ ?_ ?_)),h₂⟩,?_⟩
  · exact mul_pos two_pos (lt_max_of_lt_left hp)
  · exact mul_le_mul_of_nonneg_left (max_le (hessianMax_ge (by simp [hessianExponents]))
      (hessianMax_ge (by simp [hessianExponents]))) two_pos.le
  · rw [div_le_iff₀ (by linarith [hm.2])]
    nlinarith [hm.1,hm.2]

/-- Admissible Hessian constants and both tolerances exist. No
reference parameter occurs in the statement. -/
theorem elliptic_tolerances : ∃ (M : ℝ → ℝ) (γ β : ℝ), Admissible M ∧
    γ ∈ Ioo (0:ℝ) (1/10) ∧ β ∈ Ioo (0:ℝ) (1/10) ∧ Tolerances M γ β ∧
      γ / (1 - γ) ≤ chartTolerance :=
  ⟨Mₚ,tolerance,tolerance,admissible,tolerance_mem,tolerance_mem,tolerance_spec⟩

end Curvature.Final
