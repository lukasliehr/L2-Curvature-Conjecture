import Curvature.Sobolev.Hs

/-!
# Inclusions in the complex Sobolev scale

The change from order `s` to `r ≤ s` multiplies the stored coordinate by
`a_d ^ (r-s)`. All inclusions preserve the unweighted Fourier class. The
embedding in physical `L²` is defined only for nonnegative order.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Real ENNReal

namespace Curvature.Sobolev.Hs

variable {s r t : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem ratio_memLp (hrs : r ≤ s) :
    MemLp (fun ξ : Domain d ↦ Complex.ofReal (weight ξ ^ (r - s))) ⊤ := by
  have hc : Continuous (fun ξ : Domain d ↦ Complex.ofReal (weight ξ ^ (r - s))) :=
    Complex.continuous_ofReal.comp (weight_pow_growth (V := Domain d) (r - s)).1.continuous
  refine memLp_top_of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_pos_of_pos (weight_pos ξ) (r - s)).le]
  exact weight_pow_sub_le hrs _

/-- `sc:fourier:hilbert-spaces` (d). The order change as a bounded linear map. -/
def lower (hrs : r ≤ s) : Hs s d E →L[ℂ] Hs r d E :=
  let B := ContinuousLinearMap.lsmul ℂ (E := E) ℂ
  let c := (ratio_memLp (d := d) hrs).toLp _
  (store r d E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
  B.holderL volume ⊤ 2 2 c ∘L (store s d E).toContinuousLinearEquiv.toContinuousLinearMap

theorem lower_stored (hrs : r ≤ s) (f : Hs s d E) :
    (lower hrs f).stored =ᵐ[volume] (fun ξ ↦ weight ξ ^ (r - s) • f.stored ξ) := by
  let B := ContinuousLinearMap.lsmul ℂ (E := E) ℂ
  let c := (ratio_memLp (d := d) hrs).toLp _
  have he : (lower hrs f).stored =ᵐ[volume] fun ξ ↦ c ξ • f.stored ξ :=
    B.coeFn_holder (r := 2) c f.stored
  filter_upwards [he, (ratio_memLp (d := d) hrs).coeFn_toLp] with ξ hξ hc
  change _ = Complex.ofReal _ at hc
  change c ξ = _ at hc
  rw [hξ, hc, Complex.coe_smul]

theorem norm_lower_le (hrs : r ≤ s) (f : Hs s d E) : ‖lower hrs f‖ ≤ ‖f‖ := by
  change ‖(lower hrs f).stored‖ ≤ ‖f.stored‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lower_stored hrs f] with ξ hξ
  rw [hξ, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) (r - s)).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_pow_sub_le hrs ξ)

theorem opNorm_lower_le (hrs : r ≤ s) :
    ‖lower (d := d) (E := E) hrs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_lower_le hrs f

theorem frequency_lower (hrs : r ≤ s) (f : Hs s d E) :
    (lower hrs f).frequency =ᵐ[volume] f.frequency := by
  filter_upwards [lower_stored hrs f] with ξ hξ
  rw [frequency, hξ, frequency, ← mul_smul, ← Real.rpow_add (weight_pos ξ),
    show -r + (r - s) = -s by ring]

theorem lower_injective (hrs : r ≤ s) : Function.Injective (lower (d := d) (E := E) hrs) := by
  intro f g h
  apply frequency_ext
  exact (frequency_lower hrs f).symm.trans (h.symm ▸ frequency_lower hrs g)

theorem lower_trans (hrt : r ≤ t) (hts : t ≤ s) (f : Hs s d E) :
    lower hrt (lower hts f) = lower (hrt.trans hts) f :=
  frequency_ext (((frequency_lower hrt _).trans (frequency_lower hts f)).trans
    (frequency_lower (hrt.trans hts) f).symm)

theorem lower_ofSchwartz (hrs : r ≤ s) (φ : 𝓢(Domain d, E)) :
    lower hrs (ofSchwartz s φ) = ofSchwartz r φ :=
  frequency_ext (((frequency_lower hrs _).trans (frequency_ofSchwartz s φ)).trans
    (frequency_ofSchwartz r φ).symm)

variable [CompleteSpace E]

/-- `st:fourier:Hs-def` (3). The physical class at nonnegative order. -/
def physical (hs : 0 ≤ s) : Hs s d E →L[ℂ] L2Class d E :=
  fourierInvCLM ℂ _ ∘L (store 0 d E).toContinuousLinearEquiv.toContinuousLinearMap ∘L lower hs

theorem physical_injective (hs : 0 ≤ s) :
    Function.Injective (physical (d := d) (E := E) hs) :=
  (Lp.fourierTransformₗᵢ (Domain d) E).symm.injective.comp
    ((store 0 d E).injective.comp (lower_injective hs))

theorem physical_norm_le (hs : 0 ≤ s) (f : Hs s d E) : ‖physical hs f‖ ≤ ‖f‖ := by
  change ‖(Lp.fourierTransformₗᵢ (Domain d) E).symm (store 0 d E (lower hs f))‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact norm_lower_le hs _

theorem physical_ofSchwartz (hs : 0 ≤ s) (φ : 𝓢(Domain d, E)) :
    physical hs (ofSchwartz s φ) = φ.toLp 2 := by
  change 𝓕⁻ (lower hs (ofSchwartz s φ)).stored = _
  rw [lower_ofSchwartz, ofSchwartz_stored, weightSchwartz_zero,
    ← SchwartzMap.toLp_fourier_eq, fourierInv_fourier_eq]

theorem fourier_physical (hs : 0 ≤ s) (f : Hs s d E) :
    (𝓕 (physical hs f) : L2Class d E) =ᵐ[volume] f.frequency := by
  change (𝓕 (𝓕⁻ (lower hs f).stored) : L2Class d E) =ᵐ[volume] _
  rw [fourier_fourierInv_eq]
  filter_upwards [frequency_lower hs f] with ξ hξ
  simpa only [frequency, neg_zero, Real.rpow_zero, one_smul] using hξ

/-- The physical range consists exactly of classes with the specified
weighted-square-integrable transform. -/
theorem mem_range_physical_iff (hs : 0 ≤ s) (g : L2Class d E) :
    g ∈ Set.range (physical (d := d) (E := E) hs) ↔
      MemLp (fun ξ ↦ weight ξ ^ s • (𝓕 g : L2Class d E) ξ) 2 := by
  constructor
  · rintro ⟨f, rfl⟩
    apply f.memLp_weighted.ae_eq
    filter_upwards [fourier_physical hs f] with ξ hξ using by rw [hξ]
  · intro hg
    obtain ⟨f, hf, _⟩ := existsUnique_of_frequency hg
    refine ⟨f, (Lp.fourierTransformₗᵢ (Domain d) E).injective ?_⟩
    exact Lp.ext ((fourier_physical hs f).trans hf)

end Curvature.Sobolev.Hs
