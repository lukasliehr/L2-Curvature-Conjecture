import Curvature.Aggregation.CapInputs.Pairing
import Curvature.Aggregation.OrientedGram.ProductMeasures
import Curvature.Aggregation.SpectralData

/-!
# Compact annular cap domains and spectral weights

Lemma `st:fd143-1:annular-weights`. The annular caps `𝒜_σ = {ξ ∈ 𝒜 : |ω - σ| ≤ δ}`, `ω = ξ/|ξ|`,
of the annulus `𝒜 = {Λ/2 ≤ |ξ| ≤ 2Λ}` are compact and the annular Lebesgue measure is finite. Each
cap carries the pullback of the annular measure by its inclusion. For a Borel `h₀ ∈ L²(𝒜)` and
Borel weights with values in `[0,1]` the weight `η_ν(ω) η_ν'(ω') h₀(ξ) conj (h₀(ξ'))` is absolutely
integrable for the product measure. Unit normals with a lower chord bound are separated on
separated caps.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Angular (Space Sphere)
open CapInputs (pairWeight)
open Initial.Differentiate (unit unit_apply unit_measurable)
open Spectral (Datum annulus annulus_support)

/-! ### The annular caps -/

/-- The annular cap `𝒜_σ = {ξ ∈ 𝒜 : |ω - σ| ≤ δ}` with `ω = ξ/|ξ|`. -/
def capAnnulus (Λ δ : ℝ) (σ : Sphere) : Set Space :=
  {ξ | ξ ∈ annulus Λ ∧ ‖(unit ξ).val - σ.val‖ ≤ δ}

/-- The annular Lebesgue measure pulled back to a subset by its inclusion. -/
def annularMeasure (Λ : ℝ) (A : Set Space) : Measure A :=
  (volume.restrict (annulus Λ)).comap ((↑) : A → Space)

variable {Λ δ : ℝ}

/-- The direction is continuous off the origin. -/
theorem unit_continuousOn : ContinuousOn unit {0}ᶜ := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
  have h : ContinuousOn (fun ξ : Space => ‖ξ‖⁻¹ • ξ) {0}ᶜ :=
    (continuous_norm.continuousOn.inv₀ fun ξ hξ => norm_ne_zero_iff.mpr hξ).smul continuousOn_id
  exact h.congr fun ξ hξ => unit_apply hξ

theorem annulus_ne {ξ : Space} (hΛ : 0 < Λ) (hξ : ξ ∈ annulus Λ) : ξ ≠ 0 := fun h =>
  (annulus_support hΛ).origin (h ▸ hξ)

/-- The two cap annuli are compact and avoid zero. -/
theorem capAnnulus_compact (hΛ : 0 < Λ) (σ : Sphere) :
    IsCompact (capAnnulus Λ δ σ) ∧ capAnnulus Λ δ σ ⊆ annulus Λ ∧ (0:Space) ∉ capAnnulus Λ δ σ := by
  have hA := (annulus_support hΛ).compact
  have hc : ContinuousOn (fun ξ : Space => ‖(unit ξ).val - σ.val‖) (annulus Λ) :=
    ((continuous_subtype_val.comp_continuousOn
      (unit_continuousOn.mono fun ξ hξ => annulus_ne hΛ hξ)).sub continuousOn_const).norm
  refine ⟨hA.of_isClosed_subset ?_ fun ξ hξ => hξ.1,fun ξ hξ => hξ.1,
    fun h => (annulus_support hΛ).origin h.1⟩
  exact hc.preimage_isClosed_of_isClosed hA.isClosed isClosed_Iic

/-- The annular measure is finite. -/
theorem annular_finite (hΛ : 0 < Λ) : IsFiniteMeasure (volume.restrict (annulus Λ)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (annulus_support hΛ).compact.measure_lt_top⟩

/-- On a Borel subset of the annulus the pulled back measure is the one of `dξ`. -/
theorem annularMeasure_eq {A : Set Space} (hA : MeasurableSet A) (hs : A ⊆ annulus Λ) :
    annularMeasure Λ A = volume.comap ((↑) : A → Space) ∧
      (annularMeasure Λ A).map (↑) = volume.restrict A := by
  have h : annularMeasure Λ A = volume.comap ((↑) : A → Space) := by
    refine Measure.ext fun s hs' => ?_
    have h₁ : MeasurableSet ((↑) '' s : Set Space) := hA.subtype_image hs'
    rw [annularMeasure,comap_subtype_coe_apply hA,comap_subtype_coe_apply hA,
      Measure.restrict_apply h₁,inter_eq_left.mpr]
    rintro _ ⟨a,-,rfl⟩
    exact hs a.2
  exact ⟨h,by rw [h,map_comap_subtype_coe hA]⟩

theorem annularMeasure_finite (hΛ : 0 < Λ) {A : Set Space} (hA : MeasurableSet A) :
    IsFiniteMeasure (annularMeasure Λ A) := by
  haveI := annular_finite hΛ
  refine ⟨?_⟩
  rw [annularMeasure,comap_subtype_coe_apply hA]
  exact measure_lt_top _ _

/-- Integrals over a product of two Borel subsets of the annulus for the product of the pulled back
measures are the integrals over the product set. -/
theorem annular_product (hΛ : 0 < Λ) {A A' : Set Space} (hA : MeasurableSet A)
    (hA' : MeasurableSet A') (hs : A ⊆ annulus Λ) (hs' : A' ⊆ annulus Λ) :
    MeasurePreserving (fun z : A × A' => ((z.1 : Space),(z.2 : Space)))
      ((annularMeasure Λ A).prod (annularMeasure Λ A')) (volume.restrict (A ×ˢ A')) ∧
    MeasurableEmbedding fun z : A × A' => ((z.1 : Space),(z.2 : Space)) := by
  haveI := annularMeasure_finite hΛ hA
  haveI := annularMeasure_finite hΛ hA'
  have h₁ : MeasurePreserving ((↑) : A → Space) (annularMeasure Λ A) (volume.restrict A) :=
    ⟨measurable_subtype_coe,(annularMeasure_eq hA hs).2⟩
  have h₂ : MeasurePreserving ((↑) : A' → Space) (annularMeasure Λ A') (volume.restrict A') :=
    ⟨measurable_subtype_coe,(annularMeasure_eq hA' hs').2⟩
  have h := h₁.prod h₂
  rw [Measure.prod_restrict] at h
  exact ⟨h,(MeasurableEmbedding.subtype_coe hA).prodMap (MeasurableEmbedding.subtype_coe hA')⟩

/-! ### The spectral weight -/

/-- A Borel function in `L²(𝒜)` is in `L¹(𝒜)`. For Borel weights with values in `[0,1]` the weight
`w = η_ν(ω) η_ν'(ω') h₀(ξ) conj (h₀(ξ'))` is Borel and `∫_𝒫 |w| ≤ (∫_𝒜 |h₀|)² < ∞` for the product
`𝒫` of two Borel subsets of the annulus. -/
theorem weight_integrable (hΛ : 0 < Λ) {h₀ : Space → ℂ} (d : Datum (annulus Λ) h₀)
    {η η' : Sphere → ℝ} (hη : Measurable η) (hη' : Measurable η') (h₁ : ∀ α, η α ∈ Icc 0 1)
    (h₁' : ∀ α, η' α ∈ Icc 0 1) {A A' : Set Space} (hA : MeasurableSet A)
    (hA' : MeasurableSet A') (hs : A ⊆ annulus Λ) (hs' : A' ⊆ annulus Λ) :
    IntegrableOn h₀ (annulus Λ) ∧ Measurable (pairWeight η η' h₀) ∧
    ∫⁻ z, ‖pairWeight η η' h₀ (z.1,z.2)‖ₑ ∂(annularMeasure Λ A).prod (annularMeasure Λ A') ≤
      (∫⁻ ξ in annulus Λ, ‖h₀ ξ‖ₑ) ^ 2 ∧
    (∫⁻ ξ in annulus Λ, ‖h₀ ξ‖ₑ) ^ 2 < ⊤ := by
  have hi : IntegrableOn h₀ (annulus Λ) := (d.integrable (annulus_support hΛ)).integrableOn
  have hm : Measurable (pairWeight η η' h₀) :=
    (Complex.measurable_ofReal.comp ((hη.comp (unit_measurable.comp measurable_fst)).mul
      (hη'.comp (unit_measurable.comp measurable_snd)))).mul
      ((d.borel.comp measurable_fst).mul
        (Complex.continuous_conj.measurable.comp (d.borel.comp measurable_snd)))
  refine ⟨hi,hm,?_,ENNReal.pow_lt_top (hasFiniteIntegral_iff_enorm.mp hi.2)⟩
  haveI := annularMeasure_finite hΛ hA
  haveI := annularMeasure_finite hΛ hA'
  have hb (z : A × A') : ‖pairWeight η η' h₀ (z.1,z.2)‖ₑ ≤ ‖h₀ z.1‖ₑ * ‖h₀ z.2‖ₑ := by
    have h₂ : ‖((η (unit z.1) * η' (unit z.2) : ℝ) : ℂ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm,ENNReal.ofReal_le_one,Complex.norm_real,norm_mul,
        Real.norm_of_nonneg (h₁ _).1,Real.norm_of_nonneg (h₁' _).1]
      exact mul_le_one₀ (h₁ _).2 (h₁' _).1 (h₁' _).2
    rw [pairWeight,enorm_mul,enorm_mul]
    refine (mul_le_mul_left h₂ _).trans_eq ?_
    rw [one_mul,← ofReal_norm (conj (h₀ z.2)),RCLike.norm_conj,ofReal_norm]
  have hn : Measurable fun ξ => ‖h₀ ξ‖ₑ := d.borel.enorm
  have hc {B : Set Space} (hB : MeasurableSet B) (hBs : B ⊆ annulus Λ) :
      ∫⁻ ξ, ‖h₀ ξ‖ₑ ∂annularMeasure Λ B ≤ ∫⁻ ξ in annulus Λ, ‖h₀ ξ‖ₑ := by
    rw [(annularMeasure_eq hB hBs).1,(subset_measure (E := ℂ) hB).2.1 fun ξ => ‖h₀ ξ‖ₑ]
    exact lintegral_mono_set hBs
  calc ∫⁻ z, ‖pairWeight η η' h₀ (z.1,z.2)‖ₑ ∂(annularMeasure Λ A).prod (annularMeasure Λ A')
      ≤ ∫⁻ z, ‖h₀ z.1‖ₑ * ‖h₀ z.2‖ₑ ∂(annularMeasure Λ A).prod (annularMeasure Λ A') :=
        lintegral_mono hb
    _ = (∫⁻ ξ, ‖h₀ ξ‖ₑ ∂annularMeasure Λ A) * ∫⁻ ξ, ‖h₀ ξ‖ₑ ∂annularMeasure Λ A' :=
        lintegral_prod_mul (hn.comp measurable_subtype_coe).aemeasurable
          (hn.comp measurable_subtype_coe).aemeasurable
    _ ≤ _ := by
        rw [sq]
        exact mul_le_mul' (hc hA hs) (hc hA' hs')

/-- Lemma `st:fd143-1:annular-weights` on the two caps. The cap annuli are compact, the annular
measure is finite, a Borel `h₀ ∈ L²(𝒜)` is in `L¹(𝒜)`, and the Borel weight `w` satisfies
`∫_𝒫 |w| ≤ (∫_𝒜 |h₀|)² < ∞` on `𝒫 = 𝒜_ν × 𝒜_ν'` for Borel weights with values in `[0,1]`. -/
theorem annular_weights (hΛ : 1 ≤ Λ) (ν ν' : Sphere) :
    IsCompact (capAnnulus Λ δ ν) ∧ IsCompact (capAnnulus Λ δ ν') ∧
    IsFiniteMeasure (volume.restrict (annulus Λ)) ∧
    ∀ h₀ : Space → ℂ, Datum (annulus Λ) h₀ → ∀ η η' : Sphere → ℝ, Measurable η → Measurable η' →
      (∀ α, η α ∈ Icc 0 1) → (∀ α, η' α ∈ Icc 0 1) →
        IntegrableOn h₀ (annulus Λ) ∧ Measurable (pairWeight η η' h₀) ∧
        ∫⁻ z, ‖pairWeight η η' h₀ (z.1,z.2)‖ₑ ∂(annularMeasure Λ (capAnnulus Λ δ ν)).prod
          (annularMeasure Λ (capAnnulus Λ δ ν')) ≤ (∫⁻ ξ in annulus Λ, ‖h₀ ξ‖ₑ) ^ 2 ∧
        (∫⁻ ξ in annulus Λ, ‖h₀ ξ‖ₑ) ^ 2 < ⊤ := by
  have h := zero_lt_one.trans_le hΛ
  obtain ⟨h₁,h₂,-⟩ := capAnnulus_compact (δ := δ) h ν
  obtain ⟨h₃,h₄,-⟩ := capAnnulus_compact (δ := δ) h ν'
  exact ⟨h₁,h₃,annular_finite h,fun h₀ d η η' m m' r r' =>
    weight_integrable h d m m' r r' h₁.measurableSet h₃.measurableSet h₂ h₄⟩

/-! ### Separation of the normals -/

/-- The scalar part of the separation: a chord `D` between unit vectors with `D² = 2(1 - s)`. -/
theorem separation_scalar {K r x y D s : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hr : 2 * √Λ * δ < r)
    (hs : r ≤ √Λ * y) (hx : y - 2 * δ ≤ x) (hD : K⁻¹ * x ≤ D) (hq : D ^ 2 = 2 * (1 - s)) :
    (r - 2 * √Λ * δ) ^ 2 / (2 * K ^ 2 * Λ) ≤ 1 - s ∧
      0 < (r - 2 * √Λ * δ) ^ 2 / (2 * K ^ 2 * Λ) := by
  have h₀ : 0 < √Λ := Real.sqrt_pos.mpr hΛ
  have h₁ : 0 < r - 2 * √Λ * δ := sub_pos.mpr hr
  have h₂ : (r - 2 * √Λ * δ) / √Λ ≤ x := by
    rw [div_le_iff₀ h₀]
    nlinarith [mul_le_mul_of_nonneg_left hx h₀.le]
  have h₃ : (r - 2 * √Λ * δ) / (K * √Λ) ≤ D := by
    refine le_trans ?_ hD
    rw [mul_comm K,← div_div,div_eq_inv_mul _ K]
    exact mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr hK).le
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  rw [hq,div_pow,mul_pow,Real.sq_sqrt hΛ.le] at h₄
  refine ⟨?_,by positivity⟩
  rw [show (r - 2 * √Λ * δ) ^ 2 / (2 * K ^ 2 * Λ) = (r - 2 * √Λ * δ) ^ 2 / (K ^ 2 * Λ) / 2 by
    field_simp]
  linarith

/-- Directions in the two caps have a distance at least `|ν - ν'| - 2δ`. -/
theorem cap_distance {α β ν ν' : Sphere} (hα : ‖α.val - ν.val‖ ≤ δ) (hβ : ‖β.val - ν'.val‖ ≤ δ) :
    ‖ν.val - ν'.val‖ - 2 * δ ≤ ‖α.val - β.val‖ := by
  have h : ν.val - ν'.val = -(α.val - ν.val) + (α.val - β.val) + (β.val - ν'.val) := by abel
  have h₁ := (norm_add_le (-(α.val - ν.val) + (α.val - β.val)) (β.val - ν'.val)).trans
    (add_le_add_left (norm_add_le _ _) _)
  rw [← h,norm_neg] at h₁
  linarith

/-- For unit vectors `N_α` of a real inner product space over the two caps with
`|N_α - N_β| ≥ K⁻¹|α - β|`, and centres with `√Λ|ν - ν'| ≥ r_* > 2√Λ δ`, the quantity
`1 - ⟨N_ω,N_ω'⟩` is at least `(r_* - 2√Λ δ)²/(2K²Λ) > 0` on the product of the annular caps. -/
theorem normal_separation {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (hΛ : 0 < Λ)
    {ν ν' : Sphere} {N : Sphere → W} {K r : ℝ} (hK : 1 ≤ K)
    (hN : ∀ α ∈ {α : Sphere | ‖α.val - ν.val‖ ≤ δ} ∪ {α | ‖α.val - ν'.val‖ ≤ δ}, ‖N α‖ = 1)
    (hc : ∀ α ∈ {α : Sphere | ‖α.val - ν.val‖ ≤ δ} ∪ {α | ‖α.val - ν'.val‖ ≤ δ},
      ∀ β ∈ {α : Sphere | ‖α.val - ν.val‖ ≤ δ} ∪ {α | ‖α.val - ν'.val‖ ≤ δ},
        K⁻¹ * ‖α.val - β.val‖ ≤ ‖N α - N β‖)
    (hr : 2 * √Λ * δ < r) (hs : r ≤ √Λ * ‖ν.val - ν'.val‖) :
    ∀ ξ ∈ capAnnulus Λ δ ν, ∀ ξ' ∈ capAnnulus Λ δ ν',
      (r - 2 * √Λ * δ) ^ 2 / (2 * K ^ 2 * Λ) ≤ 1 - inner ℝ (N (unit ξ)) (N (unit ξ')) ∧
        0 < (r - 2 * √Λ * δ) ^ 2 / (2 * K ^ 2 * Λ) := by
  intro ξ hξ ξ' hξ'
  refine separation_scalar hΛ (zero_lt_one.trans_le hK) hr hs (cap_distance hξ.2 hξ'.2)
    (hc _ (.inl hξ.2) _ (.inr hξ'.2)) ?_
  rw [norm_sub_sq_real,hN _ (.inl hξ.2),hN _ (.inr hξ'.2)]
  ring

end Curvature.Aggregation.OrientedGram
