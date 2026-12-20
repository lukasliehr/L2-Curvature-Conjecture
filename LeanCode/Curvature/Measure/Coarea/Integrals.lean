import Curvature.Measure.GeometryBackground
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Curvature.Measure.Divergence.Chart

/-!
# Borel sections, completed representatives and formal adjoints

Part 6, Definition 30.6 (`st:coarea:conventions`), items C3 and C4.
A family of measures on the ambient space may be the pushforwards of
the individual section measures. A nonnegative disintegration makes
the exceptional set for complex section integrals null.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal Manifold

noncomputable section

namespace Curvature.Coarea

/-- Box normalization for Euclidean volume, including empty boxes. -/
theorem box_volume {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    volume {x : EuclideanSpace ℝ ι | ∀ i, a i ≤ x i ∧ x i ≤ b i} =
      ∏ i, ENNReal.ofReal (b i - a i) := by
  have he : {x : EuclideanSpace ℝ ι | ∀ i, a i ≤ x i ∧ x i ≤ b i} =
      WithLp.ofLp ⁻¹' Icc a b := by
    ext x
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩,
      fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
  rw [he, (PiLp.volume_preserving_ofLp ι).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

section Sections

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {κ : X → Measure Y} {f : Y → ℂ}

/-- For completed integrable data choose an originally measurable,
absolutely integrable representative before evaluating any sections. -/
theorem complex_representative
    (hf : Integrable (α := NullMeasurableSpace Y ν) f ν.completion) :
    ∃ g : Y → ℂ, Measurable g ∧ f =ᵐ[ν] g ∧ Integrable g ν ∧
      (∫ y, g y ∂ν) = ∫ y, f y ∂ν.completion := by
  obtain ⟨g, hg, he, hi, hI⟩ := exists_integrable_representative_of_completion hf
  exact ⟨g, hg.measurable, he, hi, hI⟩

/-- The good parameters are exactly those with finite absolute integral. -/
def finiteSections (κ : X → Measure Y) (f : Y → ℂ) : Set X :=
  {x | (∫⁻ y, ‖f y‖ₑ ∂κ x) < ∞}

/-- The inner integral is set to zero on the exceptional parameter set. -/
def sectionIntegral (κ : X → Measure Y) (f : Y → ℂ) : X → ℂ :=
  (finiteSections κ f).indicator (fun x ↦ ∫ y, f y ∂κ x)

omit [MeasurableSpace X] in
theorem mem_finiteSections (hf : Measurable f) (x : X) :
    x ∈ finiteSections κ f ↔ Integrable f (κ x) :=
  ⟨fun hx ↦ ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr hx⟩,
    fun h ↦ hasFiniteIntegral_iff_enorm.mp h.2⟩

omit [MeasurableSpace X] in
theorem sectionIntegral_eq (hf : Measurable f) (x : X) :
    sectionIntegral κ f x = ∫ y, f y ∂κ x := by
  by_cases hx : x ∈ finiteSections κ f
  · exact indicator_of_mem hx _
  · rw [sectionIntegral, indicator_of_notMem hx, integral_undef (mt (mem_finiteSections hf x).mpr hx)]

/-- Nonnegative section measurability suffices also for the complex
Bochner convention. No global finite-mass requirement is imposed. -/
theorem measurable_sections (hf : Measurable f)
    (hk : ∀ g : Y → ℝ≥0∞, Measurable g → Measurable (fun x ↦ ∫⁻ y, g y ∂κ x)) :
    MeasurableSet (finiteSections κ f) ∧ Measurable (sectionIntegral κ f) := by
  have hs : MeasurableSet (finiteSections κ f) :=
    measurableSet_lt (hk _ hf.enorm) measurable_const
  let R := fun (g : Y → ℝ) (x : X) ↦
    (∫⁻ y, ENNReal.ofReal (g y) ∂κ x).toReal - (∫⁻ y, ENNReal.ofReal (-g y) ∂κ x).toReal
  have hR (g : Y → ℝ) (hg : Measurable g) : Measurable (R g) :=
    (hk _ hg.ennreal_ofReal).ennreal_toReal.sub (hk _ hg.neg.ennreal_ofReal).ennreal_toReal
  let G := fun x ↦ (R (Complex.re ∘ f) x : ℂ) + (R (Complex.im ∘ f) x : ℂ) * Complex.I
  have hG : Measurable G :=
    (Complex.measurable_ofReal.comp (hR _ (Complex.continuous_re.measurable.comp hf))).add
      ((Complex.measurable_ofReal.comp (hR _ (Complex.continuous_im.measurable.comp hf))).mul
        measurable_const)
  refine ⟨hs, ?_⟩
  have he : sectionIntegral κ f = (finiteSections κ f).indicator G := by
    apply Set.indicator_congr
    intro x hx
    have hi := (mem_finiteSections hf x).mp hx
    have hr : R (Complex.re ∘ f) x = (∫ y, f y ∂κ x).re :=
      (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.re).symm.trans (integral_re hi)
    have hm : R (Complex.im ∘ f) x = (∫ y, f y ∂κ x).im :=
      (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.im).symm.trans (integral_im hi)
    unfold G
    rw [hr, hm, Complex.re_add_im]
  exact he.symm ▸ hG.indicator hs

/-- The zero assignment in C3 affects only an outer null set. -/
theorem ae_finiteSections (hf : Measurable f) (hi : Integrable f ν)
    (hk : ∀ g : Y → ℝ≥0∞, Measurable g → Measurable (fun x ↦ ∫⁻ y, g y ∂κ x))
    (hdis : ∀ g : Y → ℝ≥0∞, Measurable g →
      (∫⁻ y, g y ∂ν) = ∫⁻ x, ∫⁻ y, g y ∂κ x ∂μ) :
    ∀ᵐ x ∂μ, x ∈ finiteSections κ f := by
  have h := hasFiniteIntegral_iff_enorm.mp hi.2
  rw [hdis _ hf.enorm] at h
  exact ae_lt_top (hk _ hf.enorm) h.ne

end Sections

/-- Item C4. The test class is a set of pairs, allowing support
requirements on the intersection. Membership requires both integrals
to be absolutely convergent. -/
def HasFormalAdjoint {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] (ν : Measure M)
    (X : ∀ p : M, TangentSpace I p) (δ : M → ℝ) (tests : Set ((M → ℝ) × (M → ℝ))) : Prop :=
  ContMDiff I I.tangent 1 (T% X) ∧ Measurable δ ∧ ∀ f h, (f,h) ∈ tests →
    Integrable (fun p ↦ f p * mvfderiv I h p (X p)) ν ∧
    Integrable (fun p ↦ h p * (mvfderiv I f p (X p) + δ p * f p)) ν ∧
    (∫ p, f p * mvfderiv I h p (X p) ∂ν) =
      -(∫ p, h p * (mvfderiv I f p (X p) + δ p * f p) ∂ν)

end Curvature.Coarea
