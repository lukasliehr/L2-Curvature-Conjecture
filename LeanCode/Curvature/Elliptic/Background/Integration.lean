import Curvature.Measure.PolarIntegral
import Curvature.Measure.Diffeomorphism
import Curvature.Measure.Holder
import Curvature.Fourier.Background.MeasureRules
import Curvature.Fourier.Background.Transforms
import Curvature.Sobolev.ComplexTests
import Curvature.Hilbert.Limits

/-!
# Fourier, measure and convergence facts for the elliptic estimates

Part 2, Remark 7.1 (`st:elliptic:background`), items B1, B5, B7, B8
and the measure calculations in B11. The product integrals, convergence
and weak-test separation statements are shared with the Fourier and
wave background. Relative to the completion we retain the same
representatives and the Borel exceptional set.
-/

open Filter MeasureTheory Metric Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal Topology SchwartzMap Real Pointwise

namespace Curvature.Elliptic

open Sobolev

section Fourier

variable {E : Type*} [NormedAddCommGroup E] {d : ℕ}

/-- The two signs are fixed by their Schwartz formulas, and both
extensions preserve the L² norm. -/
theorem fourier_classes [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (u : Lp E 2 (volume : Measure (Domain d))) (φ : 𝓢(Domain d, E)) :
    letI : CompleteSpace E := FiniteDimensional.complete ℂ E
    𝓕⁻ (𝓕 u) = u ∧ 𝓕 (𝓕⁻ u) = u ∧ ‖𝓕 u‖ = ‖u‖ ∧ ‖𝓕⁻ u‖ = ‖u‖ ∧
    𝓕 (φ.toLp 2) = (𝓕 φ).toLp 2 ∧ 𝓕⁻ (φ.toLp 2) = (𝓕⁻ φ).toLp 2 ∧
    ∀ ξ, (𝓕 φ) ξ = (∫ x, kernel (-2 * π) x ξ • φ x) ∧
      (𝓕⁻ φ) ξ = (∫ x, kernel (2 * π) x ξ • φ x) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨hl, hr, hn, -⟩ := plancherel u u
  exact ⟨hl, hr, hn, (Lp.fourierTransformₗᵢ (Domain d) E).symm.norm_map u,
    SchwartzMap.toLp_fourier_eq φ, SchwartzMap.toLp_fourierInv_eq φ, fun ξ ↦
      ⟨(Fourier.schwartz_kernel_formulas φ ξ).1, (Fourier.schwartz_kernel_formulas φ ξ).2.1⟩⟩

theorem real_inclusion [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Opens (Domain d)} {f g : Domain d → E} {vs : List (Domain d)}
    (hw : HasWeakDeriv volume Ω vs f g) (p : ℝ≥0∞) :
    HasWeakDeriv volume Ω vs (Complexified.embed ∘ f) (Complexified.embed ∘ g) ∧
    (MemLp (Complexified.embed ∘ f) p volume ↔ MemLp f p volume) ∧
    eLpNorm (Complexified.embed ∘ f) p volume = eLpNorm f p volume :=
  ⟨weakDeriv_embed_iff.mpr hw, Complexified.memLp_embed_iff,
    eLpNorm_congr_norm_ae (.of_forall fun x ↦ Complexified.embed.norm_map (f x))⟩

end Fourier

/-- B5, with a real contraction constant and convergence from every point. -/
theorem contraction_fixed_point {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    {K : ℝ} (hK : 0 ≤ K) (hk : K < 1) {F : M → M}
    (h : ∀ x y, dist (F x) (F y) ≤ K * dist x y) :
    ∃ z, F z = z ∧ (∀ y, F y = y → y = z) ∧
      ∀ x, Tendsto (fun n ↦ F^[n] x) atTop (𝓝 z) := by
  let k : ℝ≥0 := ⟨K, hK⟩
  have hc : ContractingWith k F := ⟨hk, LipschitzWith.of_dist_le_mul h⟩
  exact ⟨hc.fixedPoint F, hc.fixedPoint_isFixedPt, fun _ ↦ hc.fixedPoint_unique,
    hc.tendsto_iterate_fixedPoint⟩

/-- The extension is exactly zero at the origin and off the open ray. -/
noncomputable def radialValue (Φ : Ioi (0 : ℝ) → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  if h : r ∈ Ioi (0 : ℝ) then Φ ⟨r,h⟩ else 0

theorem radial_integral {Φ : Ioi (0 : ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    radialValue Φ 0 = 0 ∧ Measurable (fun x : Domain 3 ↦ radialValue Φ ‖x‖) ∧
    (∫⁻ x : Domain 3, radialValue Φ ‖x‖) = ENNReal.ofReal (4 * π) *
      ∫⁻ r in Ioi (0 : ℝ), radialValue Φ r * ENNReal.ofReal (r ^ 2) := by
  have hm : Measurable (radialValue Φ) := hΦ.dite (measurable_const (a := 0)) measurableSet_Ioi
  have hh : Measurable (fun x : Domain 3 ↦ radialValue Φ ‖x‖) := hm.comp (continuous_norm (E := Domain 3)).measurable
  refine ⟨by simp [radialValue], hh, ?_⟩
  rw [lintegral_polar_three hh, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have he (ω : Angular.Sphere) : ‖r • (ω : Angular.Space)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere, Real.norm_of_nonneg (le_of_lt hr), mul_one]
  simp only [he, lintegral_const, Angular.sphere_mass_ennreal]
  ring

section Measures

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f g : X → E}

theorem measurable_version [MeasurableSpace E] [BorelSpace E]
    (hf : AEStronglyMeasurable f μ) :
    ∃ u : X → E, Measurable u ∧ StronglyMeasurable u ∧ f =ᵐ[μ] u :=
  ⟨hf.mk f, hf.measurable_mk, hf.stronglyMeasurable_mk, hf.ae_eq_mk⟩

theorem measurable_version_completion [MeasurableSpace E] [BorelSpace E]
    (hf : AEStronglyMeasurable (α := NullMeasurableSpace X μ) f μ.completion) :
    ∃ u : X → E, Measurable u ∧ StronglyMeasurable u ∧ f =ᵐ[μ.completion] u :=
  measurable_version (aestronglyMeasurable_of_completion (μ := μ) hf)

omit [NormedAddCommGroup E] in
theorem agree_off_measurable_null (h : f =ᵐ[μ.completion] g) :
    ∃ N : Set X, MeasurableSet N ∧ μ N = 0 ∧ EqOn f g Nᶜ := by
  obtain ⟨N, hs, hm, hn⟩ := exists_measurable_superset_of_null (μ := μ)
    (ae_iff.mp (show f =ᵐ[μ] g from h))
  exact ⟨N, hm, hn, fun _ hx ↦ by_contra fun he ↦ hx (hs he)⟩

omit [NormedAddCommGroup E] in
theorem essential_bound (a : X → ℝ≥0∞) (μ : Measure X) : ∀ᵐ x ∂μ, a x ≤ essSup a μ :=
  ENNReal.ae_le_essSup a

theorem lp_complete [CompleteSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X)
    (v : Lp E p μ) :
    Nonempty (NormedAddCommGroup (Lp E p μ)) ∧ CompleteSpace (Lp E p μ) ∧
      ‖v‖ = (eLpNorm v p μ).toReal := ⟨⟨inferInstance⟩, inferInstance, Lp.norm_def _⟩

end Measures

section Volume
variable {d : ℕ}

theorem volume_properties (d : ℕ) (A : Set (Domain d)) :
    (volume : Measure (Domain d)).IsAddHaarMeasure ∧
    SigmaFinite ((volume : Measure (Domain d)).restrict A) ∧
    SFinite ((volume : Measure (Domain d)).restrict A) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem translate_measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Domain d)
    {f : Domain d → E} (hf : Integrable f) {g : Domain d → ℝ≥0∞} (hg : Measurable g) :
    MeasurePreserving (fun x ↦ b+x) volume volume ∧
    (∃ e : Domain d ≃ᵐ Domain d, (∀ x, e x = b+x) ∧ ∀ x, e.symm x = x-b) ∧
    Integrable (fun x ↦ f (b+x)) ∧ (∫ x, f (b+x)) = (∫ x, f x) ∧
    (∫⁻ x, g (b+x)) = ∫⁻ x, g x := by
  have ht := measurePreserving_add_left volume b
  exact ⟨ht, ⟨(Homeomorph.addLeft b).toMeasurableEquiv, fun _ ↦ rfl,
    fun x ↦ by change -b+x = x-b; abel⟩, ht.integrable_comp_of_integrable hf,
    integral_add_left_eq_self f b, ht.lintegral_comp hg⟩

theorem volume_scale (A : Set (Domain d)) {s : ℝ} (hs : 0 < s) :
    volume (s • A) = ENNReal.ofReal (s ^ d) * volume A := by
  rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hs _)]

theorem volume_point_ball [NeZero d] (x : Domain d) {r : ℝ} (hr : 0 < r) :
    volume {x} = 0 ∧ 0 < volume (ball x r) :=
  ⟨measure_singleton x, measure_ball_pos _ _ hr⟩

end Volume
end Curvature.Elliptic
