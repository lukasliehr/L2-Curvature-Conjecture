import Curvature.Measure.Representative
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Products, limits and weighted pushforwards for slab cutoffs

Items (4), (11) and (12) of `st:bel:cutoff-background`. The two
orders of integration use the same representatives. The general
normed-space identities use the total integral of Part 1.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Bel.Cutoff

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Y}

section Product

variable [SFinite μ] [SFinite ν]

theorem tonelli {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν :=
  ⟨lintegral_prod _ hf,lintegral_prod_symm _ hf⟩

theorem section_measurable (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => ∫⁻ y, f (x,y) ∂ν) ∧ Measurable (fun y => ∫⁻ x, f (x,y) ∂μ) :=
  ⟨hf.lintegral_prod_right',hf.lintegral_prod_left'⟩

theorem fubini {f : X × Y → E} (hf : Integrable f (μ.prod ν)) :
    (∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν) ∧
    (∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ) ∧
    (∫ z, f z ∂μ.prod ν) = ∫ x, ∫ y, f (x,y) ∂ν ∂μ ∧
    (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x,y) ∂μ ∂ν :=
  ⟨hf.prod_right_ae,hf.prod_left_ae,integral_prod _ hf,integral_prod_symm _ hf⟩

end Product

theorem monotone_limit (μ : Measure X) {f : ℕ → X → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hm : Monotone f) :
    (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ :=
  lintegral_iSup hf hm

theorem fatou (μ : Measure X) {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    (∫⁻ x, liminf (fun n => f n x) atTop ∂μ) ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le hf

theorem dominated_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → X → E} {f : X → E} {g : X → ℝ} (hg : Integrable g μ)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ)
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ g x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence g hm hb hg ht

theorem dominated_sequence {F : ℕ → X → E} {f : X → E} {g : X → ℝ} (hg : Integrable g μ)
    (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ g x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  dominated_filter hg (Eventually.of_forall hm) (Eventually.of_forall hb) ht

theorem borel_version [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {f : X → Y} (hf : NullMeasurable f μ) :
    ∃ F, Measurable F ∧ f =ᵐ[μ] F :=
  exists_measurable_representative hf

theorem nonnegative_version {f : X → ℝ} (hf : NullMeasurable f μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ f x) : ∃ F, Measurable F ∧ f =ᵐ[μ] F ∧ ∀ x, 0 ≤ F x :=
  exists_nonneg_measurable_representative hf hp

section RealIntegral

theorem compact_integrable (μ : Measure X) [TopologicalSpace X] [T2Space X]
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hk : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) :
    μ K < ⊤ ∧ IntegrableOn f K μ :=
  ⟨hk.measure_lt_top,hf.integrableOn_compact hk⟩

theorem finite_integrable (μ : Measure X) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [BorelSpace X] [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

theorem real_integral_congr {f g : X → ℝ} (he : f =ᵐ[μ] g) :
    (∫ x, f x ∂μ) = ∫ x, g x ∂μ := integral_congr_ae he

theorem real_integral_nonneg (μ : Measure X) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ∫ x, f x ∂μ := integral_nonneg hf

theorem real_integral_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  integral_finsetSum s hf

theorem real_integral_neg (μ : Measure X) (f : X → ℝ) :
    (∫ x, -f x ∂μ) = -(∫ x, f x ∂μ) := integral_neg f

end RealIntegral

theorem weighted_map (μ : Measure X) {w : X → ℝ≥0∞} (hw : Measurable w)
    {Y₀ : X → Y} (hy : Measurable Y₀) :
    let ν := (μ.withDensity w).map Y₀
    (∀ s : Set Y, MeasurableSet s → ν s = ∫⁻ x in Y₀ ⁻¹' s, w x ∂μ) ∧
    ∀ f : Y → ℝ≥0∞, Measurable f → (∫⁻ y, f y ∂ν) = ∫⁻ x, w x * f (Y₀ x) ∂μ := by
  intro ν
  constructor
  · intro s hs
    rw [show ν = (μ.withDensity w).map Y₀ from rfl,Measure.map_apply hy hs,withDensity_apply _ (hy hs)]
  · intro f hf
    rw [show ν = (μ.withDensity w).map Y₀ from rfl,lintegral_map hf hy]
    exact lintegral_withDensity_eq_lintegral_mul μ hw (hf.comp hy)

theorem restricted_sum {ι : Type*} [Countable ι] (ν : ι → Measure Y) {D : ι → Set Y}
    (hD : ∀ i, MeasurableSet (D i)) {s : Set Y} (hs : MeasurableSet s) :
    (Measure.sum fun i => (ν i).restrict (D i)) s = ∑' i, ν i (s ∩ D i) := by
  rw [Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  rw [Measure.restrict_apply' (hD i)]

end Curvature.Bel.Cutoff
