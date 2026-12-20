import Curvature.Measure.Mollifier.Weak
import Curvature.Measure.Representative

/-!
# Bilinear convolution with smooth compactly supported tests

Part 3, Lemmas 11.8 and 11.9 (`st:fm011-1:test-convolution` and
`st:fm011-1:borel`). The convolution formula holds at every point
for every representative of the locally integrable input.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Convolution

namespace Curvature.Sobolev

variable {V E F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E]

theorem euclidean_borel_representative (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [MeasurableSpace E] [BorelSpace E] {L : V → E}
    (hm : Measurable (α := NullMeasurableSpace V volume) L) :
    ∃ B : V → E, Measurable B ∧ L =ᵐ[(volume : Measure V).completion] B := by
  letI : ProperSpace E := FiniteDimensional.proper 𝕜 E
  exact exists_measurable_representative (μ := volume) hm

variable [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {L : V → E} {f : V → F}

theorem locallyIntegrable_norm_input [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hm : Measurable (α := NullMeasurableSpace V volume) L)
    (hi : LocallyIntegrable (fun y ↦ ‖L y‖)) : LocallyIntegrable L := by
  have ha : AEStronglyMeasurable L volume :=
    (show NullMeasurable L volume from hm).aemeasurable.aestronglyMeasurable
  exact hi.mono ha (.of_forall fun y ↦ by simp)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem compact_directional (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (vs : List V) : HasCompactSupport (directional vs f) := by
  let φ : 𝓓((⊤ : Opens V), F) := ⟨f, hf, hk, subset_univ _⟩
  have hs := (testD vs φ).hasCompactSupport
  rw [← directional_testD] at hs
  exact hs

theorem test_convolution (B : E →L[ℝ] F →L[ℝ] G) (hL : LocallyIntegrable L)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    (∀ x, Integrable (fun y ↦ B (L y) (f (x-y)))) ∧
    ContDiff ℝ ∞ (fun x ↦ ∫ y, B (L y) (f (x-y))) ∧
    ∀ vs : List V, ∀ x,
      Integrable (fun y ↦ B (L y) (directional vs f (x-y))) ∧
      directional vs (fun z ↦ ∫ y, B (L y) (f (z-y))) x =
        ∫ y, B (L y) (directional vs f (x-y)) := by
  have hc := directional_contDiff hf
  have hd (vs : List V) : directional vs (L ⋆[B, volume] f) =
      L ⋆[B, volume] (directional vs f) := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [directional, ih]
      funext x
      have h := (compact_directional hf hk vs).hasFDerivAt_convolution_right B hL
        ((hc vs).of_le (by simp)) x
      have hi := ((compact_directional hf hk vs).fderiv ℝ).convolutionExists_right
        (B.precompR V) hL ((hc vs).continuous_fderiv (by simp)) x
      rw [h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi]
      rfl
  exact ⟨hk.convolutionExists_right B hL hf.continuous,
    hk.contDiff_convolution_right B hL hf, fun vs x ↦
      ⟨(compact_directional hf hk vs).convolutionExists_right B hL (hc vs).continuous x,
        congrFun (hd vs) x⟩⟩

/-- Coordinate form, starting with Lebesgue measurability and local
integrability of the scalar norm. -/
theorem test_convolution_partial {d : ℕ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (B : E →L[ℝ] F →L[ℝ] G) {K : Domain d → E} {φ : Domain d → F}
    (hm : Measurable (α := NullMeasurableSpace (Domain d) volume) K)
    (hi : LocallyIntegrable (fun y ↦ ‖K y‖)) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∀ x, Integrable (fun y ↦ B (K y) (φ (x-y)))) ∧
    ContDiff ℝ ∞ (fun x ↦ ∫ y, B (K y) (φ (x-y))) ∧
    ∀ α : MultiIndex d, ∀ x,
      Integrable (fun y ↦ B (K y) (directional (coordinateDirections α) φ (x-y))) ∧
      directional (coordinateDirections α) (fun z ↦ ∫ y, B (K y) (φ (z-y))) x =
        ∫ y, B (K y) (directional (coordinateDirections α) φ (x-y)) := by
  have h := test_convolution B (locallyIntegrable_norm_input hm hi) hφ hk
  exact ⟨h.1, h.2.1, fun α ↦ h.2.2 (coordinateDirections α)⟩

end Curvature.Sobolev
