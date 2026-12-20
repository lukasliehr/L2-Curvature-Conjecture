import Curvature.Elliptic.CZBackground.Measure

/-!
# Euclidean integration in the Calderón–Zygmund background

Part 3, Remark 11.1 (`st:cz-a:background`), items B4, B5, B7, B12 and
B13. Lebesgue classes on the completed measure are transported through
the Borel polar formula by means of a strongly measurable version.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff

namespace Curvature.Elliptic.CZ

open Sobolev Angular

theorem completed_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {f : Space → E}
    (hf : Integrable (α := NullMeasurableSpace Space volume) f volume.completion) :
    ∃ g : Space → E, Measurable g ∧ f =ᵐ[(volume : Measure Space).completion] g ∧
      Integrable g volume ∧
      (∫ y, f y ∂(volume : Measure Space).completion) =
        ∫ r in Ioi (0 : ℝ), r ^ 2 • ∫ w : Sphere, g (r • (w : Space)) ∂σ := by
  obtain ⟨g, hg, he, hi, hh⟩ := exists_integrable_representative_of_completion hf
  exact ⟨g, hg.measurable, he, hi, hh.symm.trans (integral_polar_three hi)⟩

theorem scalar_convolution {d : ℕ} {𝕜 E : Type*} [RCLike 𝕜] [FiniteDimensional ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    {K : Domain d → 𝕜} {φ : Domain d → E}
    (hm : Measurable (α := NullMeasurableSpace (Domain d) volume) K)
    (hi : LocallyIntegrable (fun y ↦ ‖K y‖)) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∀ x, Integrable (fun y ↦ K y • φ (x-y))) ∧
    ContDiff ℝ ∞ (fun x ↦ ∫ y, K y • φ (x-y)) ∧
    ∀ α : MultiIndex d, ∀ x,
      Integrable (fun y ↦ K y • directional (coordinateDirections α) φ (x-y)) ∧
      directional (coordinateDirections α) (fun z ↦ ∫ y, K y • φ (z-y)) x =
        ∫ y, K y • directional (coordinateDirections α) φ (x-y) :=
  test_convolution_partial (ContinuousLinearMap.lsmul (E := E) ℝ 𝕜) hm hi hφ hk

theorem convolution_congr {d : ℕ} {E F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E → F → G) {K L : Domain d → E} (h : K =ᵐ[(volume : Measure (Domain d)).completion] L)
    (φ : Domain d → F) (x : Domain d) :
    (Integrable (fun y ↦ B (K y) (φ (x-y))) ↔ Integrable (fun y ↦ B (L y) (φ (x-y)))) ∧
    (∫ y, B (K y) (φ (x-y))) = ∫ y, B (L y) (φ (x-y)) := by
  have he : (fun y ↦ B (K y) (φ (x-y))) =ᵐ[volume] fun y ↦ B (L y) (φ (x-y)) :=
    (show K =ᵐ[volume] L from h).mono fun y hy ↦ congrArg (fun z ↦ B z (φ (x-y))) hy
  exact ⟨integrable_congr he, integral_congr_ae he⟩

theorem ball_finite {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ProperSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (x : X) (r : ℝ) :
    μ (ball x r) < ⊤ := measure_ball_lt_top

theorem proper_euclidean (d : ℕ) :
    ProperSpace (Domain d) ∧ (volume : Measure (Domain d)).IsAddHaarMeasure ∧
      IsFiniteMeasureOnCompacts (volume : Measure (Domain d)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem affine_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : AffineSubspace ℝ E) (hS : S ≠ ⊤) :
    μ (S : Set E) = 0 ∧ μ.completion (S : Set E) = 0 :=
  ⟨μ.addHaar_affineSubspace S hS, μ.addHaar_affineSubspace S hS⟩

theorem translation {X E : Type*} [MeasurableSpace X] [AddGroup X] [MeasurableAdd X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [μ.IsAddLeftInvariant]
    {f : X → E} (hf : Integrable f μ) (b : X) :
    Integrable (fun x ↦ f (b+x)) μ ∧ (∫ x, f (b+x) ∂μ) = ∫ x, f x ∂μ :=
  ⟨hf.comp_add_left b, integral_add_left_eq_self f b⟩

theorem radial_formula {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure V) [μ.IsAddHaarMeasure]
    (H : ℝ → E) :
    (Integrable (fun x ↦ H ‖x‖) μ ↔
      IntegrableOn (fun r ↦ r ^ (Module.finrank ℝ V - 1) • H r) (Ioi 0)) ∧
    (∫ x, H ‖x‖ ∂μ) = (Module.finrank ℝ V : ℝ) • μ.real (ball 0 1) •
      ∫ r in Ioi (0:ℝ), r ^ (Module.finrank ℝ V - 1) • H r := by
  refine ⟨integrable_fun_norm_addHaar μ, ?_⟩
  rw [integral_fun_norm_addHaar μ H, Nat.cast_smul_eq_nsmul]

end Curvature.Elliptic.CZ
