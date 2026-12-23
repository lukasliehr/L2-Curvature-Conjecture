import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Term by term integration of a series of bilinear products

For Lemma `st:fd144-1:separate`, at one physical point. The integrand on a product of two measure
spaces is a series of bilinear expressions in functions of one variable. If the product of the raw
lengths of the two factors has a finite integral, every term integrates to the bilinear expression
in the two integrals. This also holds if one of the two factors is not integrable, since the other
one vanishes almost everywhere in this case. The integral of the series is bounded by the series of
the products of the lengths of the integrals.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.CapTransfer

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁}
    {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂]

section Term

variable {E₁ E₂ W : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] (β : E₁ →L[ℝ] E₂ →L[ℝ] W) {G₁ : Ω₁ → E₁} {G₂ : Ω₂ → E₂}

/-- The integral of a bilinear product of two integrable functions. -/
theorem integral_bilinear (h₁ : Integrable G₁ μ₁) (h₂ : Integrable G₂ μ₂) :
    ∫ z, β (G₁ z.1) (G₂ z.2) ∂μ₁.prod μ₂ = β (∫ x, G₁ x ∂μ₁) (∫ y, G₂ y ∂μ₂) := by
  have hi : Integrable (fun z : Ω₁ × Ω₂ => β (G₁ z.1) (G₂ z.2)) (μ₁.prod μ₂) :=
    h₁.op_fst_snd (op := fun x y => β x y) β.continuous₂ ⟨‖β‖,β.le_opNorm₂⟩ h₂
  rw [integral_prod _ hi]
  have h₃ (x : Ω₁) : ∫ y, β (G₁ x) (G₂ y) ∂μ₂ = β (G₁ x) (∫ y, G₂ y ∂μ₂) :=
    (β (G₁ x)).integral_comp_comm h₂
  simp only [h₃]
  exact (β.flip (∫ y, G₂ y ∂μ₂)).integral_comp_comm h₁

variable {H₁ : Ω₁ → ℝ≥0∞} {H₂ : Ω₂ → ℝ≥0∞} (hG₁ : AEStronglyMeasurable G₁ μ₁)
    (hG₂ : AEStronglyMeasurable G₂ μ₂) (hH₁ : AEMeasurable H₁ μ₁) (hH₂ : AEMeasurable H₂ μ₂)
    {ρ₁ ρ₂ : ℝ≥0∞} (hρ₁ : ρ₁ ≠ ⊤) (hρ₂ : ρ₂ ≠ ⊤) (h₁ : ∀ x, ‖G₁ x‖ₑ ≤ ρ₁ * H₁ x)
    (h₂ : ∀ y, ‖G₂ y‖ₑ ≤ ρ₂ * H₂ y) (hH : (∫⁻ x, H₁ x ∂μ₁) * (∫⁻ y, H₂ y ∂μ₂) ≠ ⊤)
    {V₁ : E₁} {V₂ : E₂} (hV₁ : ∫⁻ x, H₁ x ∂μ₁ ≠ ⊤ → V₁ = ∫ x, G₁ x ∂μ₁)
    (hV₂ : ∫⁻ y, H₂ y ∂μ₂ ≠ ⊤ → V₂ = ∫ y, G₂ y ∂μ₂)
include hG₁ hG₂ hH₁ hH₂ hρ₁ hρ₂ h₁ h₂ hH hV₁ hV₂

/-- The integral of a bilinear product if only the product of the raw lengths has a finite integral.
The vectors `V₁`, `V₂` are the integrals of the factors whenever these converge. -/
theorem integral_raw : ∫ z, β (G₁ z.1) (G₂ z.2) ∂μ₁.prod μ₂ = β V₁ V₂ := by
  have hz₁ (h : ∫⁻ x, H₁ x ∂μ₁ = 0) : G₁ =ᵐ[μ₁] 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hH₁).mp h] with x hx
    have h' := h₁ x
    rw [hx,Pi.zero_apply,mul_zero] at h'
    exact enorm_eq_zero.mp (le_antisymm h' zero_le)
  have hz₂ (h : ∫⁻ y, H₂ y ∂μ₂ = 0) : G₂ =ᵐ[μ₂] 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hH₂).mp h] with x hx
    have h' := h₂ x
    rw [hx,Pi.zero_apply,mul_zero] at h'
    exact enorm_eq_zero.mp (le_antisymm h' zero_le)
  by_cases ht₁ : ∫⁻ x, H₁ x ∂μ₁ = ⊤
  · have h₀ : ∫⁻ y, H₂ y ∂μ₂ = 0 := by
      by_contra h
      exact hH (by rw [ht₁,ENNReal.top_mul h])
    have h₃ : V₂ = 0 := by
      rw [hV₂ (h₀ ▸ ENNReal.zero_ne_top),integral_congr_ae (hz₂ h₀)]
      exact integral_zero _ _
    rw [h₃,map_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hz₂ h₀)] with z hz
    rw [hz,Pi.zero_apply,map_zero,Pi.zero_apply]
  by_cases ht₂ : ∫⁻ y, H₂ y ∂μ₂ = ⊤
  · have h₀ : ∫⁻ x, H₁ x ∂μ₁ = 0 := by
      by_contra h
      exact hH (by rw [ht₂,ENNReal.mul_top h])
    have h₃ : V₁ = 0 := by
      rw [hV₁ (h₀ ▸ ENNReal.zero_ne_top),integral_congr_ae (hz₁ h₀)]
      exact integral_zero _ _
    rw [h₃,map_zero,zero_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hz₁ h₀)] with z hz
    rw [hz,Pi.zero_apply,map_zero,zero_apply,Pi.zero_apply]
  have hi₁ : Integrable G₁ μ₁ := by
    refine ⟨hG₁,(lintegral_mono h₁).trans_lt ?_⟩
    rw [lintegral_const_mul' _ _ hρ₁]
    exact ENNReal.mul_lt_top hρ₁.lt_top (lt_top_iff_ne_top.mpr ht₁)
  have hi₂ : Integrable G₂ μ₂ := by
    refine ⟨hG₂,(lintegral_mono h₂).trans_lt ?_⟩
    rw [lintegral_const_mul' _ _ hρ₂]
    exact ENNReal.mul_lt_top hρ₂.lt_top (lt_top_iff_ne_top.mpr ht₂)
  rw [integral_bilinear β hi₁ hi₂,hV₁ ht₁,hV₂ ht₂]

end Term

section Series

variable {N : Type*} [Countable N] {E₁ E₂ : N → Type*} [∀ n, NormedAddCommGroup (E₁ n)]
    [∀ n, NormedSpace ℝ (E₁ n)] [∀ n, CompleteSpace (E₁ n)] [∀ n, NormedAddCommGroup (E₂ n)]
    [∀ n, NormedSpace ℝ (E₂ n)] [∀ n, CompleteSpace (E₂ n)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (β : ∀ n, E₁ n →L[ℝ] E₂ n →L[ℝ] W) {G₁ : ∀ n, Ω₁ → E₁ n} {G₂ : ∀ n, Ω₂ → E₂ n}
    {H₁ : Ω₁ → ℝ≥0∞} {H₂ : Ω₂ → ℝ≥0∞} (hG₁ : ∀ n, AEStronglyMeasurable (G₁ n) μ₁)
    (hG₂ : ∀ n, AEStronglyMeasurable (G₂ n) μ₂) (hH₁ : AEMeasurable H₁ μ₁)
    (hH₂ : AEMeasurable H₂ μ₂) {ρ₁ ρ₂ s : N → ℝ≥0∞} (hρ₁ : ∀ n, ρ₁ n ≠ ⊤) (hρ₂ : ∀ n, ρ₂ n ≠ ⊤)
    (h₁ : ∀ n x, ‖G₁ n x‖ₑ ≤ ρ₁ n * H₁ x) (h₂ : ∀ n y, ‖G₂ n y‖ₑ ≤ ρ₂ n * H₂ y)
    (hH : (∫⁻ x, H₁ x ∂μ₁) * (∫⁻ y, H₂ y ∂μ₂) ≠ ⊤)
    (hβ : ∀ n x y, ‖β n x y‖ₑ ≤ s n * (‖x‖ₑ * ‖y‖ₑ))
    (hs : ∑' n, s n * (ρ₁ n * ρ₂ n) ≠ ⊤)
include hH₁ hH₂ h₁ h₂ hH hβ hs

omit [Countable N] [∀ n, CompleteSpace (E₁ n)] [∀ n, CompleteSpace (E₂ n)] [CompleteSpace W]
  [SFinite μ₁] in
/-- The sum of the integrals of the lengths of all terms is finite. -/
theorem series_absolute : ∑' n, ∫⁻ z, ‖β n (G₁ n z.1) (G₂ n z.2)‖ₑ ∂μ₁.prod μ₂ ≠ ⊤ := by
  have h (n : N) : ∫⁻ z, ‖β n (G₁ n z.1) (G₂ n z.2)‖ₑ ∂μ₁.prod μ₂ ≤
      s n * (ρ₁ n * ρ₂ n) * ((∫⁻ x, H₁ x ∂μ₁) * ∫⁻ y, H₂ y ∂μ₂) := by
    have hm : AEMeasurable (fun z : Ω₁ × Ω₂ => H₁ z.1 * H₂ z.2) (μ₁.prod μ₂) :=
      hH₁.comp_fst.mul hH₂.comp_snd
    rw [← lintegral_prod_mul hH₁ hH₂,← lintegral_const_mul'' _ hm]
    refine lintegral_mono fun z => (hβ n _ _).trans ?_
    calc s n * (‖G₁ n z.1‖ₑ * ‖G₂ n z.2‖ₑ) ≤ s n * ((ρ₁ n * H₁ z.1) * (ρ₂ n * H₂ z.2)) :=
          mul_le_mul' le_rfl (mul_le_mul' (h₁ n _) (h₂ n _))
      _ = _ := by ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h)
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top hs hH

include hG₁ hG₂ in
/-- The integral of a series of bilinear products is bounded by the series of the products of the
lengths of the two integrals. -/
theorem series_bound {V₁ : ∀ n, E₁ n} {V₂ : ∀ n, E₂ n} (hρ₁ : ∀ n, ρ₁ n ≠ ⊤)
    (hρ₂ : ∀ n, ρ₂ n ≠ ⊤) (hV₁ : ∫⁻ x, H₁ x ∂μ₁ ≠ ⊤ → ∀ n, V₁ n = ∫ x, G₁ n x ∂μ₁)
    (hV₂ : ∫⁻ y, H₂ y ∂μ₂ ≠ ⊤ → ∀ n, V₂ n = ∫ y, G₂ n y ∂μ₂) {F : Ω₁ × Ω₂ → W}
    (hF : ∀ᵐ z ∂μ₁.prod μ₂, HasSum (fun n => β n (G₁ n z.1) (G₂ n z.2)) (F z)) :
    ‖∫ z, F z ∂μ₁.prod μ₂‖ₑ ≤ ∑' n, s n * (‖V₁ n‖ₑ * ‖V₂ n‖ₑ) := by
  have h₃ : ∫ z, F z ∂μ₁.prod μ₂ =
      ∑' n, ∫ z, β n (G₁ n z.1) (G₂ n z.2) ∂μ₁.prod μ₂ := by
    rw [← integral_tsum (fun n => (β n).aestronglyMeasurable_comp₂ (hG₁ n).comp_fst
      (hG₂ n).comp_snd) (series_absolute β hH₁ hH₂ h₁ h₂ hH hβ hs)]
    exact integral_congr_ae (hF.mono fun z hz => hz.tsum_eq.symm)
  rw [h₃]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun n => ?_)
  rw [integral_raw (β n) (hG₁ n) (hG₂ n) hH₁ hH₂ (hρ₁ n) (hρ₂ n) (h₁ n) (h₂ n) hH
    (fun h => hV₁ h n) fun h => hV₂ h n]
  exact hβ n _ _

end Series

end Curvature.Aggregation.CapTransfer
