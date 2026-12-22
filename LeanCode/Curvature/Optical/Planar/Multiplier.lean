import Curvature.Optical.Planar.Multiplier.Chain
import Curvature.Optical.Planar.Multiplier.Ordinary

/-!
# Smooth coefficients and plane Sobolev norms

Lemma 72.23 (`st:fm096-2:leaf-multiplier`). The cost is fixed by
the exponent before the coefficient and the length of the list.
The pointwise square-sum chain estimate and all Lebesgue exponents
are given by `Range.gradient_le` and `Range.gradient_lp`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Planar.Multiplier.Range

open Sharp (X Cutoff)
open Sharp.Fractional (cost)
open Sobolev (Hs Complexified classicalGradient)
open Sobolev.VectorDistribution (Test complexInjection realInjection)
open Initial.ForcedStrip.Norms (testProduct)

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : X → V} {K U : Set V} {Φ : V → ℝ} {r a : ℝ}
    (h : Range W K U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hW : MemLp (classicalGradient W) 2 volume) (C : Cutoff)
    (hr : r ∈ Ioo (0:ℝ) 1) (ha : a = r ∨ a = -r)
    [NormedAddCommGroup E]

include h hΦ hW C hr ha

theorem complex [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    ∃ M : Hs a 2 E →L[ℂ] Hs a 2 E, ‖M‖ ≤ cost r * size K Φ W ∧
      ∀ u (φ : Test 2 ℂ), (complexInjection a (M u)).val φ =
        (complexInjection a u).val
          (testProduct (coeff (Φ ∘ W)) (Multiplier.smooth (h.composition hΦ)) φ) := by
  obtain ⟨A⟩ := h.scalar hΦ hW C hr ha
  obtain ⟨B⟩ := lists (E := E) (h.composition hΦ) A
  exact ⟨B.op,B.bound,B.distribution⟩

theorem real [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ M : Hs.realSpace a 2 E →L[ℝ] Hs.realSpace a 2 E, ‖M‖ ≤ cost r * size K Φ W ∧
      ∀ u (φ : Test 2 ℝ), (realInjection a (M u)).val φ =
        (realInjection a u).val (realProduct (h.composition hΦ) φ) := by
  obtain ⟨A⟩ := h.scalar hΦ hW C hr ha
  obtain ⟨B⟩ := lists (E := Complexified E) (h.composition hΦ) A
  exact ⟨B.realOp,B.real_bound,B.real_distribution⟩

end Curvature.Optical.Planar.Multiplier.Range
