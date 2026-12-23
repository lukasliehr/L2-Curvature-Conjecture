import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Measurability of a varying operator applied to a datum

Lemma `st:fd161-1:moving-map`. The map `(s,γ) ↦ L_sf(γ)` is continuous in s for every γ and strongly
measurable in γ for every s, hence jointly strongly measurable on the product of the parameter
space and Γ. Compose with the measurable map `γ ↦ (b(γ),γ)`. The parameter space is the interval
`[0,S]` or any other separable metrizable space, and the bound of the operators is not needed.
-/

open MeasureTheory Set TopologicalSpace

namespace Curvature.ProductSlab.Impulse

variable {𝕜 X Y Γ : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [MeasurableSpace Γ]

section General

variable {T : Type*} [TopologicalSpace T]
    [MetrizableSpace T] [SecondCountableTopology T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {L : T → X →L[𝕜] Y} (hL : ∀ x, Continuous fun s => L s x) {b : Γ → T} (hb : Measurable b)
include hL hb

/-- Lemma `st:fd161-1:moving-map`, for the parameter space `T = [0,S]` and more generally. -/
theorem moving_map {f : Γ → X} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun γ => L (b γ) (f γ) :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun s γ => L s (f γ))
    (fun γ => hL (f γ)) fun s => (L s).continuous.comp_stronglyMeasurable hf).comp_measurable
      (hb.prodMk measurable_id)

/-- The version for almost everywhere strongly measurable data. -/
theorem moving_map_ae {ν : Measure Γ} {f : Γ → X} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun γ => L (b γ) (f γ)) ν :=
  ⟨fun γ => L (b γ) (hf.mk f γ),moving_map hL hb hf.stronglyMeasurable_mk,by
    filter_upwards [hf.ae_eq_mk] with γ hγ
    rw [← hγ]⟩

end General

/-- The statement on the interval `[0,S]`, with the uniform bound of the operators. -/
theorem moving_map_interval {S : ℝ} (_ : 0 < S) {L : Icc 0 S → X →L[𝕜] Y}
    (_ : ∃ C : ℝ, ∀ s, ‖L s‖ ≤ C) (hL : ∀ x, Continuous fun s => L s x) {b : Γ → Icc 0 S}
    (hb : Measurable b) {f : Γ → X} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun γ => L (b γ) (f γ) := moving_map hL hb hf

end Curvature.ProductSlab.Impulse
