import Curvature.Angular.Mask.Admissible
import Curvature.Angular.Transport
import Curvature.Angular.Upper

/-!
# The angular estimate after a Borel change of variables

The two chord bounds concern the forward map. The reciprocal density in each
transformed field cancels one factor of the product Jacobian. The resulting
loss in the estimate is the factor on the squared L² norm.
-/

open Filter MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Curvature.Angular

/-- Lemma 90.31 (`st:fd136-3:cross-mask`). For the restriction of either centre
to the caps meeting an arbitrary set, see `CapWeights.mask_restrict`.
The actual integral has zero value on the diagonal by `sourceIntegrand_diag`. -/
theorem cross_mask {Γ : Finset Sphere} {ρ c r K : ℝ} {η : Sphere → Sphere → ℝ}
    {M : Sphere ≃ᵐ Sphere} {J : Sphere → ℝ} {X : Sphere → Vec ℂ}
    (hK : 1 ≤ K)
    (hd : ∀ z w, z ≠ w → dist (M z) (M w) / dist z w ∈ Set.Icc K⁻¹ K)
    (hJ : Measurable J) (hb : ∀ z, (K ^ 2)⁻¹ ≤ J z ∧ J z ≤ K ^ 2)
    (hM : MeasurePreserving M (σ.withDensity fun z => ENNReal.ofReal (J z)) σ)
    (hρ : 0 < ρ) (hc : 0 < 2 * c) (hr : 2 * c < r) (hw : CapWeights Γ ρ c η)
    (hX : Measurable X) (hx : MemLp X 2 σ) (ht : ∀ z, dot (embed ℂ (M z)) (X z) = 0) :
    let m₀ := separatedMask Γ ρ r η
    let m := transportedMask M m₀
    let a := (r - 2 * c) / K
    let b := K * (r + 2 * c)
    Measurable m ∧ Admissible ρ a b m ∧
    Integrable (sourceIntegrand M m₀ X) pairMeasure ∧
    (∫ p, sourceIntegrand M m₀ X p ∂pairMeasure).re ≤
      angularConstant a b * K ^ 2 * lpNorm X 2 σ ^ 2 := by
  let m₀ := separatedMask Γ ρ r η
  have hm := hw.admissible hρ hc hr hK ((chord_bounds_iff M K).mpr hd)
  have ht' (z : Sphere) : ⟪embed ℂ (M z), X z⟫_ℂ = 0 := by rw [inner_embed, ht]
  obtain ⟨_, hz, htz, hn, hi, he⟩ :=
    transport_integral (m₀ := m₀) hK hJ hb hM hX hx ht' hm
  refine ⟨transportedMask_measurable M (hw.measurable_mask r), hm, hi, ?_⟩
  rw [he, mul_assoc]
  exact (hm.upper hz htz).trans (mul_le_mul_of_nonneg_left hn hm.constant_pos.le)

end Curvature.Angular
