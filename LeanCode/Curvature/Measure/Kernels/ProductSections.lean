import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurable product sections and absolute integrals

Lemma `st:xb-143:product-sections`. For a measurable kernel with values in a finite dimensional real
or complex space the extended integral of the norm over a section and the total Bochner integral of
the section are measurable in the parameter. A section is integrable exactly when its extended
integral is finite, and the Bochner integral is zero for the other parameters. The first measure is
arbitrary.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Measure.Kernels

variable {X Y 𝕜 E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A : X × Y → E}

/-- `N(x) = ∫⁻ ‖A(x,y)‖ dν(y)`. -/
def sectionNorm (ν : Measure Y) (A : X × Y → E) (x : X) : ℝ≥0∞ := ∫⁻ y, ‖A (x,y)‖ₑ ∂ν

/-- `B(x) = ∫ A(x,y) dν(y)`, the total Bochner integral over the real space E. -/
def sectionIntegral (ν : Measure Y) (A : X × Y → E) (x : X) : E := ∫ y, A (x,y) ∂ν

include 𝕜 in
/-- **Lemma** `st:xb-143:product-sections`. -/
theorem product_sections (hA : Measurable A) (μ : Measure X) (ν : Measure Y) [SFinite ν] :
    (Measurable (sectionNorm ν A) ∧ Measurable (sectionIntegral ν A)) ∧
      (∀ x, Integrable (fun y => A (x,y)) ν ↔ sectionNorm ν A x < ∞) ∧
      MeasurableSet {x | sectionNorm ν A x < ∞} ∧
      (∀ x, sectionNorm ν A x = ∞ → sectionIntegral ν A x = 0) ∧
      (Integrable A (μ.prod ν) ↔ ∫⁻ z, ‖A z‖ₑ ∂(μ.prod ν) < ∞) := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have hs (x : X) : StronglyMeasurable fun y => A (x,y) :=
    (hA.comp measurable_prodMk_left).stronglyMeasurable
  have hN : Measurable (sectionNorm ν A) := hA.enorm.lintegral_prod_right'
  have hi (x : X) : Integrable (fun y => A (x,y)) ν ↔ sectionNorm ν A x < ∞ :=
    ⟨fun h => h.2,fun h => ⟨(hs x).aestronglyMeasurable,h⟩⟩
  exact ⟨⟨hN,(hA.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable⟩,hi,
    measurableSet_lt hN measurable_const,
    fun x hx => integral_undef fun h => ((hi x).mp h).ne hx,
    fun h => h.2,fun h => ⟨hA.stronglyMeasurable.aestronglyMeasurable,h⟩⟩

end Curvature.Measure.Kernels
