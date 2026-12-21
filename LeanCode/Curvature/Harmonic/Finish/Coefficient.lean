import Curvature.Harmonic.Finish.Coefficient.Cutoff

/-!
# The cutoff coefficient of the harmonic equation

Lemma `st:fd019-3:coefficient`. The bound is chosen before the
input metric. Both the domain and whole-space H² terms use the
square sum of the three ordered L² sizes.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish
open Extension.Ball.Density
open RicciCoordinates (Mat)

open Coefficient

theorem coefficient : ∃ A : ℝ, 1 ≤ A ∧ ∀ {g : X → Mat 3},
    ContDiffOn ℝ ∞ g (ball 0 4) → (∀ x ∈ ball 0 4, (g x).IsSymm) →
    beta g ≤ ENNReal.ofReal (1 / 4) →
    (∀ x ∈ ball 0 4, (g x).PosDef) ∧ ∃ q : X → Mat 3,
      ContDiff ℝ ∞ q ∧ (∀ x, (q x).IsSymm) ∧ HasCompactSupport (q - 1) ∧
      tsupport (q - 1) ⊆ ball 0 (15/4) ∧ EqOn q (densityMatrix ∘ g) (ball 0 (7/2)) ∧
      eLpNorm (q - 1) ⊤ volume + h2 univ (q - 1) +
        eLpNorm (D₁ g) 6 (volume.restrict (ball 0 (15/4))) ≤ ENNReal.ofReal A * beta g := by
  obtain ⟨C,hC,hb⟩ := perturb_bounds
  have hc := zero_lt_one.trans_le hC
  have hd := majorantFactor_pos
  have he := sixFactor_pos
  have hp : 0 ≤ 3 * C * majorantFactor := by positivity
  refine ⟨C + 3 * C * majorantFactor + sixFactor,
    hC.trans ((le_add_of_nonneg_right hp).trans (le_add_of_nonneg_right he.le)), ?_⟩
  intro g hs hsym hβ
  have hpos : ∀ x ∈ ball (0 : X) 4, (g x).PosDef :=
    fun x hx => positive_of_close (hsym x hx) (pointwise hs hβ hx).2
  have heq : 1 + perturb g - 1 = perturb g := add_sub_cancel_left _ _
  refine ⟨hpos,1 + perturb g, contDiff_const.add (smooth hs hpos),symmetric hsym,
    heq.symm ▸ compact g,?_,agrees g,?_⟩
  · rw [heq]
    exact support g
  · obtain ⟨h₀,h₂⟩ := hb hs hsym hβ
    rw [heq, ENNReal.ofReal_add (add_nonneg hc.le hp) he.le,
      ENNReal.ofReal_add hc.le hp, add_mul, add_mul]
    exact add_le_add (add_le_add h₀ h₂) (gradient_six hs).2

end Curvature.Harmonic.Finish
