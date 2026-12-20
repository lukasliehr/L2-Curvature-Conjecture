import Curvature.Harmonic.Finish.Coefficient.Norms

/-!
# Real and extended order-two energy norms

For `st:fd019-3:finish-chart`, all three terms are finite when
the actual classical arrays form an ordered Sobolev family.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Harmonic.Finish
open Extension.Ball.Density
open Sobolev.Ball (Region Q size)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {f : X → E}

theorem h2_finite (h : OrderedData Ω 2 2 f (D₁ f) (D₂ f)) : h2 Ω f < ⊤ :=
  (h2_le_sum _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨h.value.2,h.first.2⟩,h.second.2⟩)

theorem h2_toReal_eq_Q (h : OrderedData Ω 2 2 f (D₁ f) (D₂ f)) :
    (h2 Ω f).toReal = Q Ω 2 f (D₁ f) (D₂ f) := by
  have hv := ENNReal.pow_ne_top (n := 2) h.value.2.ne
  have hg := ENNReal.pow_ne_top (n := 2) h.first.2.ne
  have ht := ENNReal.pow_ne_top (n := 2) h.second.2.ne
  rw [h2, ← ENNReal.toReal_rpow]
  simp only [
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hv,hg⟩) ht,
    ENNReal.toReal_add hv hg, ENNReal.toReal_pow, Q, if_pos (by decide : 1 ≤ 2),
    if_pos le_rfl, size, Real.sqrt_eq_rpow]

end Curvature.Harmonic.Finish
