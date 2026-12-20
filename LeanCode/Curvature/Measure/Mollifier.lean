import Curvature.Measure.Completion
import Curvature.Measure.Mollifier.H1
import Curvature.Measure.Mollifier.Local
import Curvature.Measure.Mollifier.Product

/-!
# Tests, translations and mollifiers

Part 1, Lemma 4.19 (`sc:fourier:density`). For completed volume the same
field and the same approximants work with no adjustment of the radius.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature

section
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f : X → E} {p : ℝ≥0∞}

theorem eLpNorm_completion_eq (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    eLpNorm (α := NullMeasurableSpace X μ) f p μ.completion = eLpNorm f p μ :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_from_completion μ)

theorem memLp_completion_iff :
    MemLp (α := NullMeasurableSpace X μ) f p μ.completion ↔ MemLp f p μ := by
  constructor
  · intro h
    have hm := aestronglyMeasurable_of_completion (μ := μ) h.1
    exact ⟨hm, (eLpNorm_completion_eq hm p).symm.trans_lt h.2⟩
  · intro h
    exact ⟨h.1.comp_measurePreserving (measurePreserving_from_completion μ),
      (eLpNorm_completion_eq h.1 p).trans_lt h.2⟩

end

namespace Sobolev

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] {p : ℝ≥0∞} {f : V → E}

theorem exists_test_approximation_completion [NormedSpace ℝ E]
    (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp (α := NullMeasurableSpace V volume) f p volume.completion)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓(⊤, E), eLpNorm (α := NullMeasurableSpace V volume)
      (⇑φ - f) p volume.completion < ENNReal.ofReal ε := by
  have ha := memLp_completion_iff.mp hf
  obtain ⟨φ, hφ⟩ := exists_test_approximation hp hpt ha hε
  exact ⟨φ, (eLpNorm_completion_eq (φ.continuous.aestronglyMeasurable.sub ha.1) p).trans_lt hφ⟩

theorem tendsto_translate_completion (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp (α := NullMeasurableSpace V volume) f p volume.completion) :
    Tendsto (fun y : V ↦ eLpNorm (α := NullMeasurableSpace V volume)
      ((fun x : V ↦ f (x-y)) - f) p volume.completion) (𝓝 0) (𝓝 0) := by
  have ha := memLp_completion_iff.mp hf
  apply (tendsto_translate hp hpt ha).congr
  intro y
  exact (eLpNorm_completion_eq
    ((ha.1.comp_measurePreserving (measurePreserving_sub_right volume y)).sub ha.1) p).symm

theorem Mollifier.tendsto_convolve_completion [NormedSpace ℝ E] [CompleteSpace E]
    (ρ : Mollifier V) (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp (α := NullMeasurableSpace V volume) f p volume.completion)
    {α : Type*} {l : Filter α} {r : α → ℝ} (hr : ∀ i, 0 < r i)
    (hlim : Tendsto r l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (α := NullMeasurableSpace V volume)
      (ρ.convolve (hr i) f - f) p volume.completion) l (𝓝 0) := by
  have ha := memLp_completion_iff.mp hf
  apply (ρ.tendsto_convolve hp hpt ha hr hlim).congr
  intro i
  have hc := (ρ.contDiff_convolve (hr i) (ha.locallyIntegrable hp)).continuous
  exact (eLpNorm_completion_eq (hc.aestronglyMeasurable.sub ha.1) p).symm

end Sobolev
end Curvature
