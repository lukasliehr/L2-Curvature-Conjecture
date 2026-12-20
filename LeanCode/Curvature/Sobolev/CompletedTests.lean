import Curvature.Sobolev.WeakDerivative
import Curvature.Measure.Completion

/-!
# Compact test separation for completed measures

For `st:fourier:test-separation`, integrability on each compact subset
descends separately by extending the restriction by zero. No globally
measurable representative is assumed.
-/

open MeasureTheory TopologicalSpace
open scoped Distributions

namespace Curvature.Sobolev

variable {V E : Type*} [MeasurableSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure V} {f : V → E}

/-- Restriction to a measurable set commutes with descent of integrability
from the completed σ-algebra. -/
theorem integrableOn_of_completion {K : Set V} (hK : MeasurableSet K)
    (hf : IntegrableOn (α := NullMeasurableSpace V μ) f K μ.completion) :
    IntegrableOn f K μ := by
  have hi : Integrable (α := NullMeasurableSpace V μ) (K.indicator f) μ.completion :=
    (integrable_indicator_iff (hK.nullMeasurableSet (μ := μ))).mpr hf
  obtain ⟨_, _, he, hg, _⟩ := exists_integrable_representative_of_completion hi
  exact (integrable_indicator_iff hK).mp (hg.congr he.symm)

omit [CompleteSpace E] in
theorem integral_eq_completion (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂μ.completion := by
  have hid := measurePreserving_from_completion μ
  have ha : AEStronglyMeasurable f (μ.completion.map (id : NullMeasurableSpace V μ → V)) :=
    hid.map_eq.symm ▸ hf.aestronglyMeasurable
  have h := integral_map hid.aemeasurable ha
  rw [hid.map_eq] at h
  exact h

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [BorelSpace V] [FiniteDimensional ℝ V]
    {Ω : Opens V}

/-- `st:fourier:test-separation` for restrictions of the completed Borel
measure on compact sets and for the completed test integrals. -/
theorem test_separation_completion
    (hf : ∀ K : Set V, K ⊆ Ω → IsCompact K →
      IntegrableOn (α := NullMeasurableSpace V μ) f K μ.completion)
    (h : ∀ φ : 𝓓(Ω, ℝ), (∫ x in (Ω : Set V), φ x • f x ∂μ.completion) = 0) :
    f =ᵐ[μ.completion.restrict (Ω : Set V)] 0 := by
  have hl : LocallyIntegrableOn f Ω μ :=
    (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K hK hk ↦
      integrableOn_of_completion hk.measurableSet (hf K hK hk)
  have he : f =ᵐ[μ.restrict Ω] 0 := by
    refine test_separation hl fun φ ↦ ?_
    rw [test_integral_eq, integral_eq_completion (integrable_test_smul hl φ)]
    refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm (h φ)
    intro x hx
    have hz : x ∉ tsupport φ := fun hmem ↦ hx (φ.tsupport_subset hmem)
    have heq : φ (show V from x) = 0 := image_eq_zero_of_notMem_tsupport (x := (show V from x)) hz
    rw [heq, zero_smul]
  apply (ae_restrict_iff' (Ω.isOpen.measurableSet.nullMeasurableSet (μ := μ))).mpr
  exact (ae_restrict_iff' Ω.isOpen.measurableSet).mp he

end Curvature.Sobolev
