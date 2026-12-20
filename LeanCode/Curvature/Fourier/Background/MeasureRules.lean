import Curvature.Fourier.Background.Approximation
import Curvature.Fourier.Background.Dominated
import Curvature.Fourier.Background.MixedIntegral
import Curvature.Fourier.Background.Parameter
import Curvature.Einstein.Background
import Curvature.Measure.GeometryBackground
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measure and Bochner rules for Fourier analysis

Remark 4.3 (`st:fourier:background`), items (5a)–(5f) and (8).
The convergence assertions retain the chosen representatives. Products
use the product sigma algebra, including in the s-finite Tonelli rule.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Curvature.Fourier

variable {X Y B : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup B] {μ : Measure X} {ν : Measure Y}

theorem convergence_representatives {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → Lp B p μ} {v : Lp B p μ} (h : Tendsto u atTop (𝓝 v))
    {f : ℕ → X → B} {g : X → B}
    (hu : ∀ n, ⇑(u n) =ᵐ[μ] f n) (hv : ⇑v =ᵐ[μ] g) :
    TendstoInMeasure μ f atTop g ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂μ, Tendsto (fun n => f (s n) x) atTop (𝓝 (g x)) := by
  have hm := (tendstoInMeasure_of_tendsto_Lp h).congr hu hv
  exact ⟨hm, hm.exists_seq_tendsto_ae⟩

theorem monotone_ae {u : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞}
    (hu : ∀ n, AEMeasurable (u n) μ) (hm : ∀ᵐ x ∂μ, Monotone (fun n => u n x))
    (hf : ∀ᵐ x ∂μ, f x = ⨆ n, u n x) :
    (∫⁻ x, f x ∂μ) = ⨆ n, ∫⁻ x, u n x ∂μ :=
  (lintegral_congr_ae hf).trans (lintegral_iSup' hu hm)

theorem tonelli [SFinite μ] [SFinite ν] {u : X × Y → ℝ≥0∞}
    (hu : AEMeasurable u (μ.prod ν)) :
    (∫⁻ z, u z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, u (x,y) ∂ν ∂μ) ∧
    (∫⁻ z, u z ∂μ.prod ν) = (∫⁻ y, ∫⁻ x, u (x,y) ∂μ ∂ν) ∧
    (Measurable u → Measurable (fun x => ∫⁻ y, u (x,y) ∂ν) ∧
      Measurable (fun y => ∫⁻ x, u (x,y) ∂μ)) :=
  ⟨lintegral_prod u hu, lintegral_prod_symm u hu,
    fun h => ⟨h.lintegral_prod_right', h.lintegral_prod_left'⟩⟩

theorem holder_integral {p q : ℝ} (h : p.HolderConjugate q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    let A := (∫⁻ x, u x ^ p ∂μ) ^ (1 / p)
    let B := (∫⁻ x, v x ^ q ∂μ) ^ (1 / q)
    (∫⁻ x, u x * v x ∂μ) ≤ A * B ∧
    (A < ∞ → B < ∞ → (∀ᵐ x ∂μ, u x < ∞ ∧ v x < ∞) ∧
      Integrable (fun x => (u x).toReal * (v x).toReal) μ ∧
      (∫ x, (u x).toReal * (v x).toReal ∂μ) ≤ A.toReal * B.toReal) := by
  have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h hu hv
  simp only [Pi.mul_apply] at hle
  refine ⟨hle, fun ha hb => ?_⟩
  have finite {r : ℝ} {w : X → ℝ≥0∞} (hr : 0 < r) (hw : AEMeasurable w μ)
      (hi : (∫⁻ x, w x ^ r ∂μ) ^ (1 / r) < ∞) : ∀ᵐ x ∂μ, w x < ∞ := by
    have hfin : (∫⁻ x, w x ^ r ∂μ) ≠ ∞ :=
      fun he => hi.ne (ENNReal.rpow_eq_top_iff.mpr (.inr ⟨he, by positivity⟩))
    filter_upwards [ae_lt_top' (hw.pow_const r) hfin] with x hx
    by_contra! htop
    exact hx.ne (ENNReal.rpow_eq_top_iff.mpr (.inr ⟨top_unique htop, hr⟩))
  have hi := ENNReal.mul_lt_top ha hb
  have hm : AEMeasurable (fun x => u x * v x) μ := hu.mul hv
  have hf : (∫⁻ x, u x * v x ∂μ) < ∞ := hle.trans_lt hi
  refine ⟨(finite (zero_lt_one.trans (Real.holderConjugate_iff.mp h).1) hu ha).and
    (finite (zero_lt_one.trans (Real.holderConjugate_iff.mp h.symm).1) hv hb), ?_, ?_⟩
  · simpa only [ENNReal.toReal_mul] using integrable_toReal_of_lintegral_ne_top hm hf.ne
  · have hb' := ENNReal.toReal_mono hi.ne hle
    rw [ENNReal.toReal_mul, ← integral_toReal hm (ae_lt_top' hm hf.ne)] at hb'
    simpa only [ENNReal.toReal_mul] using hb'

omit [NormedAddCommGroup B] in
theorem pushforward {T : X → Y} (ht : Measurable T) :
    (∀ g : Y → ℝ≥0∞, AEMeasurable g (μ.map T) →
      (∫⁻ y, g y ∂μ.map T) = ∫⁻ x, g (T x) ∂μ) ∧
    (∀ u v : Y → B, u =ᵐ[μ.map T] v → u ∘ T =ᵐ[μ] v ∘ T) :=
  ⟨fun _ h => lintegral_map' h ht.aemeasurable, fun _ _ h => ae_eq_comp ht.aemeasurable h⟩

theorem translation (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b : V) :
    MeasurePreserving (fun x => b + x) volume volume ∧
      MeasurePreserving (fun x => x - b) volume volume :=
  ⟨measurePreserving_add_left _ b, measurePreserving_sub_right _ b⟩

theorem simple_limits (f : X → B) (μ : Measure X) :
    (StronglyMeasurable f ↔ ∃ s : ℕ → SimpleFunc X B,
      ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f x))) ∧
    (AEStronglyMeasurable f μ ↔ ∃ g, StronglyMeasurable g ∧ f =ᵐ[μ] g) ∧
    (∀ s : ℕ → SimpleFunc X B, (∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (f x))) →
      AEStronglyMeasurable f μ) ∧
    (Integrable f μ ↔ AEStronglyMeasurable f μ ∧ (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞) :=
  ⟨Iff.rfl, Iff.rfl, fun s h => aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n => ⇑(s n)) (fun n => (s n).aestronglyMeasurable) h,
    and_congr_right fun _ => hasFiniteIntegral_iff_enorm⟩

theorem strongly_measurable_of_separable [MeasurableSpace B] [BorelSpace B]
    [TopologicalSpace.SeparableSpace B] {f : X → B} (hf : Measurable f) :
    StronglyMeasurable f := hf.stronglyMeasurable

variable [NormedSpace ℝ B]

theorem bochner_pushforward {T : X → Y} (ht : Measurable T) {g : Y → B}
    (hg : AEStronglyMeasurable g (μ.map T)) :
    (Integrable g (μ.map T) ↔ Integrable (g ∘ T) μ) ∧
      (∫ y, g y ∂μ.map T) = ∫ x, g (T x) ∂μ :=
  ⟨integrable_map_measure hg ht.aemeasurable, integral_map ht.aemeasurable hg⟩

theorem bochner_rules [CompleteSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 B] [NormedSpace 𝕜 F]
    {f g : X → B} (hf : Integrable f μ) (hg : f =ᵐ[μ] g) (L : B →L[𝕜] F) :
    (∫ x, f x ∂μ) = (∫ x, g x ∂μ) ∧
    ‖∫ x, f x ∂μ‖ ≤ (∫ x, ‖f x‖ ∂μ) ∧
    (∫ x, L (f x) ∂μ) = L (∫ x, f x ∂μ) :=
  ⟨integral_congr_ae hg, norm_integral_le_integral_norm _, L.integral_comp_comm hf⟩

end Curvature.Fourier
