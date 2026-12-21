import Curvature.Measure.Coarea.NullMeasures.Disintegration

/-!
# Complex disintegration along the optical label

For sc:coarea:null-measures (iii), push each sheet measure into the
common spacetime and apply the existing complex disintegration lemma
to the weighted Borel family. Return to the varying subtypes in both
the absolute-integrability test and the inner integral.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting


namespace SheetDisintegration

variable {M : Type*} [MeasurableSpace M] {u : M → ℝ} {μ : Measure M}
    {ν : ∀ s, Measure (Sheet u s)} {w : M → ℝ}
    (δ : SheetDisintegration μ ν w) {F : M → ℂ}

def kernel (_δ : SheetDisintegration μ ν w) (s : ℝ) : Measure M :=
  ((ν s).map Subtype.val).withDensity (fun p => ENNReal.ofReal (w p))

theorem lintegral_kernel (s : ℝ) {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂δ.kernel s) = ∫⁻ q, f q.val * ENNReal.ofReal (w q.val) ∂ν s := by
  have hw := δ.measurable.ennreal_ofReal
  rw [kernel,lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_map (hw.mul hf) measurable_subtype_coe]
  exact lintegral_congr fun _ => mul_comm _ _

theorem finite_iff (hf : Measurable F) (s : ℝ) :
    s ∈ finiteSections δ.kernel F ↔ Integrable (fun q => w q.val • F q.val) (ν s) := by
  have hw := δ.measurable.ennreal_ofReal
  have hlt : ∀ᵐ p ∂((ν s).map Subtype.val), ENNReal.ofReal (w p) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  rw [mem_finiteSections hf,kernel,integrable_withDensity_iff_integrable_smul' hw hlt]
  simp only [ENNReal.toReal_ofReal (δ.nonneg _)]
  exact integrable_map_measure (δ.measurable.smul hf).aestronglyMeasurable
    measurable_subtype_coe.aemeasurable

theorem complex_inner (hf : Measurable F) (s : ℝ) :
    sectionIntegral δ.kernel F s = ∫ q, w q.val • F q.val ∂ν s := by
  have hw := δ.measurable.ennreal_ofReal
  have hlt : ∀ᵐ p ∂((ν s).map Subtype.val), ENNReal.ofReal (w p) < ⊤ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  rw [sectionIntegral_eq hf,kernel,integral_withDensity_eq_integral_toReal_smul hw hlt]
  simp only [ENNReal.toReal_ofReal (δ.nonneg _)]
  exact integral_map measurable_subtype_coe.aemeasurable
    (δ.measurable.smul hf).aestronglyMeasurable

include δ in
theorem complex (hf : Measurable F) (hi : Integrable F μ) :
    let A := {s : ℝ | Integrable (fun q => w q.val • F q.val) (ν s)}
    let B := fun s : ℝ => ∫ q, w q.val • F q.val ∂ν s
    MeasurableSet A ∧ (∀ᵐ s ∂volume, s ∈ A) ∧ Measurable B ∧ Integrable B volume ∧
      (∀ s ∉ A, B s = 0) ∧ (∫ p, F p ∂μ) = ∫ s, B s := by
  intro A B
  have he : A = finiteSections δ.kernel F := Set.ext fun s => (δ.finite_iff hf s).symm
  have he' : B = sectionIntegral δ.kernel F := funext fun s => (δ.complex_inner hf s).symm
  have hm (f : M → ℝ≥0∞) (h : Measurable f) :
      Measurable (fun s => ∫⁻ p, f p ∂δ.kernel s) := by
    simp_rw [δ.lintegral_kernel _ h]
    exact δ.sections f h
  have hd (f : M → ℝ≥0∞) (h : Measurable f) :
      (∫⁻ p, f p ∂μ) = ∫⁻ s : ℝ, ∫⁻ p, f p ∂δ.kernel s := by
    simp_rw [δ.lintegral_kernel _ h]
    exact δ.disintegrate f h
  obtain ⟨hs,ha,hM,hI,hE⟩ := complex_sections hm hd hf hi
  rw [he,he']
  exact ⟨hs,ha,hM,hI,fun _ h => indicator_of_notMem h _,hE⟩

end SheetDisintegration
end Curvature.Coarea
