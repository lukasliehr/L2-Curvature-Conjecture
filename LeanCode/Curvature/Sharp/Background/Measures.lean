import Curvature.Fourier.Background
import Curvature.Fourier.Background.Dominated
import Curvature.Fourier.Background.MixedIntegral
import Curvature.Fourier.ProductL2
import Curvature.Measure.ExtendedHolder
import Curvature.Heat.NonnegativeSums
import Curvature.Sharp.Subspace

/-!
# Measure and Bochner rules on the slab

Remark 23.3 (B1)–(B5), (B13). These statements keep the original
hypotheses on s-finiteness and on the target spaces. They supplement
`Fourier.tonelli`, `Fourier.mixed_integral`, `extended_holder`,
`Heat.nonnegative_sums`, `Fourier.monotone_ae`,
`Fourier.convergence_representatives`, `Fourier.ProductL2.measurable_slice`
and `Sharp.Subspace.measurable`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp.Background

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [NormedAddCommGroup E]

theorem section_right [SFinite ν] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => ∫⁻ y, f (x,y) ∂ν) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ :=
  ⟨hf.lintegral_prod_right',lintegral_prod _ hf.aemeasurable⟩

theorem section_left [SFinite μ] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun y => ∫⁻ x, f (x,y) ∂μ) :=
  hf.lintegral_prod_left'

theorem sections [SFinite μ] [SFinite ν] {s : Set (X × Y)} (hs : μ.prod ν s = 0) :
    (∀ᵐ x ∂μ, ν {y | (x,y) ∈ s} = 0) ∧ (∀ᵐ y ∂ν, μ {x | (x,y) ∈ s} = 0) := by
  have hh : ∀ᵐ z ∂μ.prod ν, z ∉ s := (ae_iff.mpr (by simpa using hs))
  have hi := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh
  refine ⟨(Measure.ae_ae_of_ae_prod hh).mono fun _ h => ?_,
    (Measure.ae_ae_of_ae_prod hi).mono fun _ h => ?_⟩
  · simpa only [not_not] using ae_iff.mp h
  · simpa only [not_not,Prod.swap_prod_mk] using ae_iff.mp h

theorem fubini [SFinite μ] [SFinite ν] [NormedSpace ℝ E] {f : X × Y → E}
    (hf : Integrable f (μ.prod ν)) :
    (∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν) ∧
    (∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ) ∧
    Integrable (fun x => ∫ y, f (x,y) ∂ν) μ ∧ Integrable (fun y => ∫ x, f (x,y) ∂μ) ν ∧
    (∫ z, f z ∂μ.prod ν) = (∫ x, ∫ y, f (x,y) ∂ν ∂μ) ∧
    (∫ z, f z ∂μ.prod ν) = (∫ y, ∫ x, f (x,y) ∂μ ∂ν) :=
  ⟨hf.prod_right_ae,hf.prod_left_ae,hf.integral_prod_left,hf.integral_prod_right,
    integral_prod _ hf,integral_prod_symm _ hf⟩

theorem minkowski [SigmaFinite μ] [SigmaFinite ν] {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p < ⊤)
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    eLpNorm (fun x => ∫⁻ y, f (x,y) ∂ν) p μ ≤
      ∫⁻ y, eLpNorm (fun x => f (x,y)) p μ ∂ν := by
  have he : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono ht.ne hp
  simp_rw [extended_norm_finite _ _ (zero_lt_one.trans_le he)]
  exact Fourier.lintegral_minkowski he hf.aemeasurable

theorem dominated [NormedSpace ℝ E] {f : ℕ → X → E} {u : X → E} {g : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : Integrable g μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ g x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    (∀ n, Integrable (f n) μ) ∧ Integrable u μ ∧
    Tendsto (fun n => ∫ x, ‖f n x - u x‖ ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  obtain ⟨hi,hu,hl⟩ := Fourier.dominated_integration hf ht hg hb
  exact ⟨hi,hu,hl,tendsto_integral_of_dominated_convergence g hf hg hb ht⟩

theorem fatou {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ) :
    (∫⁻ x, liminf (fun n => f n x) atTop ∂μ) ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le' hf

theorem complete [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ : Measure X)
    (I : Type*) [TopologicalSpace I] [CompactSpace I] :
    CompleteSpace (Lp E p μ) ∧ CompleteSpace C(I,E) :=
  ⟨inferInstance,inferInstance⟩

theorem representative [MeasurableSpace E] [BorelSpace E] [SeparableSpace E]
    {f : NullMeasurableSpace X μ → E} (hf : Measurable f) :
    ∃ g : X → E, Measurable g ∧ f =ᵐ[μ.completion] g := by
  have hn : NullMeasurable (show X → E from f) μ := hf
  exact ⟨_,hn.aemeasurable.measurable_mk,hn.aemeasurable.ae_eq_mk⟩

theorem ae_limit {B : Type*} [TopologicalSpace B] [PseudoMetrizableSpace B]
    {f : ℕ → X → B} {u : X → B} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    AEStronglyMeasurable u μ :=
  aestronglyMeasurable_of_tendsto_ae atTop hf ht

end Curvature.Sharp.Background
