import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Bounded real combinations of conjugation operators

For `st:weighted-elliptic-b:conjugation` (3) and (4), first
estimate the two real combinations of the central operator and
bounded multipliers. The sharp difference bound is independent
of these preliminary estimates.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.Weighted.Elliptic.Conjugation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def entry (L : E →L[ℝ] F) (R : F →L[ℝ] F) (T : E →L[ℝ] E) := R.comp (L.comp T)

theorem enorm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (R : F →L[ℝ] G) (T : E →L[ℝ] F) :
    ‖R.comp T‖ₑ ≤ ‖R‖ₑ * ‖T‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (R.opNorm_comp_le T)

theorem entry_bound {L : E →L[ℝ] F} {R : F →L[ℝ] F} {T : E →L[ℝ] E}
    {B C D : ℝ≥0∞} (hL : ‖L‖ₑ ≤ B) (hR : ‖R‖ₑ ≤ C) (hT : ‖T‖ₑ ≤ D) :
    ‖entry L R T‖ₑ ≤ C * (B * D) :=
  (enorm_comp R _).trans (mul_le_mul' hR ((enorm_comp L T).trans (mul_le_mul' hL hT)))

theorem sub_bound {U V : E →L[ℝ] F} {B D : ℝ≥0∞}
    (hu : ‖U‖ₑ ≤ B) (hv : ‖V‖ₑ ≤ D) : ‖U-V‖ₑ ≤ B+D := by
  refine le_trans (b := ‖U‖ₑ + ‖V‖ₑ) ?_ (add_le_add hu hv)
  rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)

def polynomial (L B₁ B₂ : E →L[ℝ] F) (p : ℝ) : E →L[ℝ] F :=
  L + p • B₁ + p^2 • B₂

theorem difference (L B₁ B₂ : E →L[ℝ] F) (p q : ℝ) :
    ‖polynomial L B₁ B₂ p - polynomial L B₁ B₂ q‖ ≤
      |p-q| * (‖B₁‖ + (|p|+|q|) * ‖B₂‖) := by
  have he : polynomial L B₁ B₂ p - polynomial L B₁ B₂ q =
      (p-q) • B₁ + (p^2-q^2) • B₂ := by
    simp only [polynomial,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,sq_sub_sq,abs_mul]
  rw [mul_comm |p+q|,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (abs_add_le p q) (norm_nonneg _))) (abs_nonneg _)

theorem sine_identity (t a b c : ℝ) :
    Real.cos t * (Real.sin t * a + Real.cos t * b + -Real.sin t * c) -
      Real.sin t * (Real.cos t * a + -Real.sin t * b + -Real.cos t * c) = b := by
  linear_combination b * Real.sin_sq_add_cos_sq t

theorem cosine_identity (t a b c : ℝ) :
    a - Real.cos t * (Real.cos t * a + -Real.sin t * b + -Real.cos t * c) -
      Real.sin t * (Real.sin t * a + Real.cos t * b + -Real.sin t * c) = c := by
  linear_combination (c-a) * Real.sin_sq_add_cos_sq t

end Curvature.Weighted.Elliptic.Conjugation
