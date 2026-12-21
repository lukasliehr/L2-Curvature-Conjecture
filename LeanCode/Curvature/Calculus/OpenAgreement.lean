import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous representatives for completed Lebesgue measure

Part 20, `st:xb-208:open-agreement`. The open-set result applies to
any measure positive on nonempty open sets, including Borel volume.
-/

open Filter MeasureTheory Set

namespace Curvature

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace E] [T2Space E] {μ : Measure X} [μ.IsOpenPosMeasure] {U : Set X}

theorem open_agreement {f g : X → E} (ho : IsOpen U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (ha : f =ᵐ[μ.completion.restrict U] g) : EqOn f g U := by
  apply Measure.eqOn_open_of_ae_eq (μ := μ) _ ho hf hg
  rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
  exact ae_imp_of_ae_restrict (μ := μ.completion) ha

/-- The version with functions whose domain is the open set itself. -/
theorem open_agreement_subtype {f g : U → E} (ho : IsOpen U) (hf : Continuous f)
    (hg : Continuous g) (ha : f =ᵐ[(μ.comap (Subtype.val : U → X)).completion] g) : f = g := by
  letI : (μ.comap (Subtype.val : U → X)).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap μ ho.isOpenEmbedding_subtypeVal
  exact Measure.eq_of_ae_eq (μ := μ.comap (Subtype.val : U → X)) ha hf hg

end Curvature
