import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Borel versions of functions measurable for the completion

Part 4, Lemma 19.19 (`st:xb-021:borel-representative`) and Part 12,
Lemma 80.9 (`st:fm115-1:density`). `NullMeasurable f μ` is measurability
for the completed domain. The conclusions use the original σ-algebra.
-/

open MeasureTheory TopologicalSpace

namespace Curvature

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Lemma 19.19. On a Borel domain, the representative is Borel. -/
theorem exists_measurable_representative {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {f : X → Y} (hf : NullMeasurable f μ) :
    ∃ g : X → Y, Measurable g ∧ f =ᵐ[μ] g :=
  ⟨hf.aemeasurable.mk f, hf.aemeasurable.measurable_mk, hf.aemeasurable.ae_eq_mk⟩

/-- Lemma 19.19, nonnegative case. Positivity in the conclusion holds everywhere. -/
theorem exists_nonneg_measurable_representative {f : X → ℝ} (hf : NullMeasurable f μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∃ g : X → ℝ, Measurable g ∧ f =ᵐ[μ] g ∧ ∀ x, 0 ≤ g x := by
  obtain ⟨g, hg, he⟩ := exists_measurable_representative hf
  refine ⟨fun x ↦ max (g x) 0, hg.max measurable_const, ?_, fun _ ↦ le_max_right _ _⟩
  filter_upwards [he, hpos] with x hx hfx
  exact hx.trans (max_eq_left (hx ▸ hfx : 0 ≤ g x)).symm

/-- Lemma 80.9. This includes real and complex functions, as well as finite
arrays. Zero is used on the Borel exceptional set, including when `M = 0`. -/
theorem exists_bounded_measurable_representative {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : X → E} (hf : NullMeasurable f μ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    ∃ g : X → E, Measurable g ∧ f =ᵐ[μ] g ∧ ∀ x, ‖g x‖ ≤ M := by
  obtain ⟨g, hg, he⟩ := exists_measurable_representative hf
  refine ⟨fun x ↦ if ‖g x‖ ≤ M then g x else 0,
    Measurable.ite (measurableSet_le hg.norm measurable_const) hg measurable_const, ?_, ?_⟩
  · filter_upwards [he, hb] with x hx hfx
    exact hx.trans (if_pos (hx ▸ hfx : ‖g x‖ ≤ M)).symm
  · intro x
    by_cases h : ‖g x‖ ≤ M
    · simpa only [if_pos h] using h
    · simpa only [if_neg h, norm_zero] using hM

end Curvature
