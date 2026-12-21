import Curvature.Analysis.DominatedLimits
import Curvature.Analysis.L2Subsequence
import Curvature.Fourier.Background.Approximation
import Curvature.Fourier.Background.MeasureRules
import Curvature.Measure.Mollifier
import Curvature.Measure.Representative
import Curvature.Parabolic.Background.Bochner
import Curvature.Wave.Background.Integration
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Measurability and limits for oriented atoms

Remark 109.1(O2),(O5),(D2),(D9) (`st:homrestart:oriented-atoms:background`).
The product σ-algebra comes first. The representative and completion
identities apply even when there is no integrability in the parameter.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Uniformity
noncomputable section

namespace Curvature.Atoms.Background

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y}

theorem measurable_integral [SFinite ν] {Q : X × Y → ℂ} (h : Measurable Q) :
    Measurable (fun x => ∫ y, Q (x,y) ∂ν) ∧
      ∀ x, ¬ Integrable (fun y => Q (x,y)) ν → (∫ y, Q (x,y) ∂ν) = 0 :=
  ⟨h.stronglyMeasurable.integral_prod_right'.measurable, fun _ => integral_undef⟩

theorem product_borel [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [BorelSpace Y] [SecondCountableTopology Y] :
    BorelSpace (X × Y) ∧ SecondCountableTopology (X × Y) ∧
      MeasurableSpace.CountablyGenerated (X × Y) := ⟨inferInstance,inferInstance,inferInstance⟩

theorem separable_lp [MeasurableSpace.CountablyGenerated X] (μ : Measure X)
    [SigmaFinite μ] (E : Type*) [NormedAddCommGroup E] [SeparableSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < ∞) :
    SecondCountableTopology (Lp E p μ) ∧ SeparableSpace (Lp E p μ) := by
  letI : Fact (p ≠ ∞) := ⟨hp.ne⟩
  letI := isSeparable_of_sigmaFinite μ
  exact ⟨inferInstance,inferInstance⟩

theorem simple_dense (μ : Measure X) (E : Type*) [NormedAddCommGroup E] :
    DenseRange ((↑) : Lp.simpleFunc E 1 μ → Lp E 1 μ) :=
  Lp.simpleFunc.denseRange (by simp)

theorem product_representative {V : Type*} [MeasurableSpace V]
    {π : Measure (X × Y)} {f : X × Y → V} (hf : AEMeasurable f π) :
    ∃ g : X × Y → V, Measurable g ∧ f =ᵐ[π] g :=
  ⟨hf.mk f,hf.measurable_mk,hf.ae_eq_mk⟩

theorem completion_rep {f : X → ℂ} (hf : NullMeasurable f μ) :
    ∃ g : X → ℂ, Measurable g ∧ f =ᵐ[μ] g ∧ ∀ p : ℝ≥0∞,
      eLpNorm (α := NullMeasurableSpace X μ) f p μ.completion = eLpNorm g p μ := by
  obtain ⟨g,hg,he⟩ := exists_measurable_representative hf
  exact ⟨g,hg,he,fun p => (eLpNorm_completion_eq
    (hg.aestronglyMeasurable.congr he.symm) p).trans (eLpNorm_congr_ae he)⟩

theorem measurable_limits {u : ℕ → X → E} {f : X → E}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    AEStronglyMeasurable f μ ∧ ∃ g : X → E, f =ᵐ[μ] g ∧
      ∃ s : ℕ → SimpleFunc X E, ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (g x)) := by
  have H := aestronglyMeasurable_of_tendsto_ae atTop hu ht
  exact ⟨H,H.mk f,H.ae_eq_mk,H.stronglyMeasurable_mk⟩

theorem borel_limit [MeasurableSpace E] [BorelSpace E] {u : ℕ → X → E} {f : X → E}
    (hu : ∀ i, Measurable (u i)) (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Measurable f := measurable_of_tendsto_metrizable hu (tendsto_pi_nhds.mpr ht)

/-- Singletons and empty compact intervals are included. -/
theorem continuous_paths {a b : ℝ} (E : Type*) [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace C(Icc a b,E) ∧
    ∀ D : Set (C(Icc a b,E) × C(Icc a b,E)), D ∈ 𝓤 C(Icc a b,E) ↔
      ∃ V ∈ 𝓤 E, {p : C(Icc a b,E) × C(Icc a b,E) | ∀ t, (p.1 t,p.2 t) ∈ V} ⊆ D := by
  refine ⟨inferInstance,fun D => ?_⟩
  rw [ContinuousMap.mem_compactConvergence_entourage_iff]
  constructor
  · rintro ⟨K,V,_,hV,h⟩
    exact ⟨V,hV,fun p hp => h (fun t _ => hp t)⟩
  · rintro ⟨V,hV,h⟩
    exact ⟨univ,V,isCompact_univ,hV,fun p hp => h (fun t => hp t (mem_univ t))⟩

theorem integral_small {D : ℕ → Set X} (hD : Tendsto (fun i => μ (D i)) atTop (𝓝 0)) :
    (∀ h : X → ℝ≥0∞, (∫⁻ x, h x ∂μ) < ∞ →
      Tendsto (fun i => ∫⁻ x in D i, h x ∂μ) atTop (𝓝 0)) ∧
    (∀ f : X → E, Integrable f μ →
      Tendsto (fun i => ∫ x in D i, ‖f x‖ ∂μ) atTop (𝓝 0)) :=
  ⟨fun _ h => tendsto_setLIntegral_zero h.ne hD,
    fun _ h => h.norm.tendsto_setIntegral_nhds_zero (s := D) hD⟩

end Curvature.Atoms.Background
