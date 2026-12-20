import Curvature.Measure.Completion
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Products of completed factors

Part 1, Lemma 4.12 (`st:xb-004:completed-products`). The identity from the
completion of the product to the product of completions is measurable and
preserves the measure. The reverse passage to the original product is used
only for the a.e. equality of representatives.
-/

open MeasureTheory Set

namespace Curvature

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)

/-- Inclusion of the two σ-algebras via the identity map. -/
theorem measurable_completed_product :
    Measurable (α := NullMeasurableSpace (X × Y) (μ.prod ν))
      (β := NullMeasurableSpace X μ × NullMeasurableSpace Y ν) id := by
  have h₁ : Measurable (α := NullMeasurableSpace (X × Y) (μ.prod ν))
      (β := NullMeasurableSpace X μ) Prod.fst := fun s hs ↦
    (show NullMeasurableSet (α := X) s μ from hs).preimage Measure.quasiMeasurePreserving_fst
  have h₂ : Measurable (α := NullMeasurableSpace (X × Y) (μ.prod ν))
      (β := NullMeasurableSpace Y ν) Prod.snd := fun s hs ↦
    (show NullMeasurableSet (α := Y) s ν from hs).preimage Measure.quasiMeasurePreserving_snd
  exact h₁.prodMk h₂

variable [SigmaFinite μ] [SigmaFinite ν]

/-- Equality on the product σ-algebra of the two completions. -/
theorem measurePreserving_completed_product :
    MeasurePreserving (α := NullMeasurableSpace (X × Y) (μ.prod ν))
      (β := NullMeasurableSpace X μ × NullMeasurableSpace Y ν)
      id (μ.prod ν).completion (μ.completion.prod ν.completion) := by
  haveI := (measurePreserving_from_completion μ).sigmaFinite
  haveI := (measurePreserving_from_completion ν).sigmaFinite
  refine ⟨measurable_completed_product μ ν, (Measure.prod_eq ?_).symm⟩
  intro s t hs ht
  rw [Measure.map_apply (measurable_completed_product μ ν) (hs.prod ht)]
  exact Measure.prod_prod (μ := μ) (ν := ν) (show Set X from s) (show Set Y from t)

/-- A second-countable Borel target includes every separable Banach space. -/
theorem completed_product_representative [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {u : NullMeasurableSpace X μ × NullMeasurableSpace Y ν → E} (hu : Measurable u) :
    ∃ g : X × Y → E, Measurable g ∧ u =ᵐ[μ.completion.prod ν.completion] g := by
  have hn : NullMeasurable (show X × Y → E from u) (μ.prod ν) :=
    hu.comp (measurable_completed_product μ ν)
  obtain ⟨g, hg, he⟩ := exists_measurable_representative hn
  haveI := (measurePreserving_from_completion μ).sigmaFinite
  haveI := (measurePreserving_from_completion ν).sigmaFinite
  have hp := (measurePreserving_from_completion μ).prod (measurePreserving_from_completion ν)
  exact ⟨g, hg, hp.quasiMeasurePreserving.ae_eq_comp he⟩

end Curvature
