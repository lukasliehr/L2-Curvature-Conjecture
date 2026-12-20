import Curvature.Angular.Identity.Kernel

/-!
# Transport of the angular quadratic form

Lemma 90.31 (`st:fd136-3:cross-mask`), measure transport in part13.tex
lines 3137–3163. A Borel equivalence sends the area weighted by `J` to round area.
On the product its density is the product of the two Jacobians. Each field
absorbs one inverse density. We transport absolute convergence together
with the complex integral.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace Curvature.Angular

/-- Substitution by a Borel equivalence with a prescribed real density.
The pointwise relation allows the Jacobian to be absorbed into the integrand. -/
theorem weighted_transport {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {M : α ≃ᵐ β} {J : α → ℝ} (hJ : Measurable J) (hj : ∀ a, 0 ≤ J a)
    (hM : MeasurePreserving M (μ.withDensity fun a => ENNReal.ofReal (J a)) ν)
    (f : α → E) (g : β → E) (he : ∀ a, J a • g (M a) = f a) :
    (Integrable f μ ↔ Integrable g ν) ∧ (∫ a, f a ∂μ) = ∫ b, g b ∂ν := by
  have hfin : ∀ᵐ a ∂μ, ENNReal.ofReal (J a) < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · rw [← hM.integrable_comp_emb M.measurableEmbedding,
      integrable_withDensity_iff_integrable_smul' hJ.ennreal_ofReal hfin]
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (hj _), he]
  · rw [← hM.integral_comp' g,
      integral_withDensity_eq_integral_toReal_smul hJ.ennreal_ofReal hfin]
    simp only [ENNReal.toReal_ofReal (hj _), he]

variable {M : Sphere ≃ᵐ Sphere} {J : Sphere → ℝ} {K ρ c C : ℝ}
  {X : Sphere → Vec ℂ} {m₀ : Sphere × Sphere → ℝ}

/-- The product substitution follows from the one-variable image measure,
using the two copies of the very same map and density. -/
theorem weighted_prod_preserving (hJ : Measurable J) (hj : ∀ z, 0 ≤ J z)
    (hM : MeasurePreserving M (σ.withDensity fun z => ENNReal.ofReal (J z)) σ) :
    MeasurePreserving (M.prodCongr M)
      (pairMeasure.withDensity fun p => ENNReal.ofReal (J p.1 * J p.2)) pairMeasure := by
  have hp := hM.prod hM
  rw [prod_withDensity hJ.ennreal_ofReal hJ.ennreal_ofReal] at hp
  simp only [ENNReal.ofReal_mul (hj _)]
  exact hp

/-- Transport the field with the inverse area density at its preimage. -/
def transportedField (M : Sphere ≃ᵐ Sphere) (J : Sphere → ℝ)
    (X : Sphere → Vec ℂ) (z : Sphere) : Vec ℂ := (J (M.symm z))⁻¹ • X (M.symm z)

theorem measurable_transportedField (M : Sphere ≃ᵐ Sphere)
    (hJ : Measurable J) (hX : Measurable X) :
    Measurable (transportedField M J X) :=
  (hJ.comp M.symm.measurable).inv.smul (hX.comp M.symm.measurable)

theorem transportedField_tangent (J : Sphere → ℝ)
    (ht : ∀ z, ⟪embed ℂ (M z), X z⟫_ℂ = 0) : Tangent (transportedField M J X) := by
  refine .of_forall fun z => ?_
  have h : ⟪embed ℂ z, X (M.symm z)⟫_ℂ = 0 := by simpa using ht (M.symm z)
  rw [transportedField, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, h, mul_zero]

/-- The area cancels one of the two inverse factors in the squared norm. -/
theorem transportedField_norm (hK : 1 ≤ K) (hJ : Measurable J)
    (hb : ∀ z, (K ^ 2)⁻¹ ≤ J z ∧ J z ≤ K ^ 2)
    (hM : MeasurePreserving M (σ.withDensity fun z => ENNReal.ofReal (J z)) σ)
    (hX : Measurable X) (hx : MemLp X 2 σ) :
    MemLp (transportedField M J X) 2 σ ∧
    lpNorm (transportedField M J X) 2 σ ^ 2 = (∫ z, ‖X z‖ ^ 2 / J z ∂σ) ∧
    lpNorm (transportedField M J X) 2 σ ^ 2 ≤ K ^ 2 * lpNorm X 2 σ ^ 2 := by
  have hk : 0 < K ^ 2 := pow_pos (zero_lt_one.trans_le hK) _
  have hj (z : Sphere) : 0 < J z := (inv_pos.mpr hk).trans_le (hb z).1
  have hle (z : Sphere) : ‖X z‖ ^ 2 / J z ≤ K ^ 2 * ‖X z‖ ^ 2 := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hk (hb z).1) (sq_nonneg _)
  have hdom := ((memLp_two_iff_integrable_sq_norm hx.1).mp hx).const_mul (K ^ 2)
  have hi : Integrable (fun z => ‖X z‖ ^ 2 / J z) σ :=
    hdom.mono_nonneg ((hX.norm.pow_const 2).div hJ).aestronglyMeasurable
      (.of_forall fun z => div_nonneg (sq_nonneg _) (hj z).le) (.of_forall hle)
  have hchange := weighted_transport hJ (fun z => (hj z).le) hM
    (fun z => ‖X z‖ ^ 2 / J z) (fun z => ‖transportedField M J X z‖ ^ 2) (by
      intro z
      rw [smul_eq_mul, transportedField, M.symm_apply_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hj z))]
      have hz := hj z
      field_simp)
  have hZ := (memLp_two_iff_integrable_sq_norm
    (measurable_transportedField M hJ hX).aestronglyMeasurable).mpr (hchange.1.mp hi)
  refine ⟨hZ, (lpNorm_two_sq_eq_integral hZ).trans hchange.2.symm, ?_⟩
  rw [lpNorm_two_sq_eq_integral hZ, ← hchange.2, lpNorm_two_sq_eq_integral hx, ← integral_const_mul]
  exact integral_mono hi hdom hle

/-- Original complex integrand in Lemma 90.31. Division at chord zero
gives zero, as required on the diagonal. -/
def sourceIntegrand (M : Sphere ≃ᵐ Sphere) (m₀ : Sphere × Sphere → ℝ)
    (X : Sphere → Vec ℂ) (p : Sphere × Sphere) : ℂ :=
  let D := (M p.1 : Space) - (M p.2 : Space)
  ((-4 * m₀ p / ‖D‖ ^ 4 : ℝ) : ℂ) *
    (dot (embed ℂ D) (X p.1) * conj (dot (embed ℂ D) (X p.2)))

@[simp] theorem sourceIntegrand_diag (M : Sphere ≃ᵐ Sphere) (m₀ : Sphere × Sphere → ℝ)
    (X : Sphere → Vec ℂ) (z : Sphere) : sourceIntegrand M m₀ X (z, z) = 0 := by
  simp [sourceIntegrand]

private theorem cancel_densities (A : Vec ℂ →L[ℂ] Vec ℂ) (U V : Vec ℂ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * b) • ⟪A (b⁻¹ • V), a⁻¹ • U⟫_ℂ = ⟪A V, U⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) b⁻¹, map_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ) a⁻¹, inner_smul_real_left, inner_smul_real_right,
    mul_smul, smul_inv_smul₀ hb.ne', smul_inv_smul₀ ha.ne']

/-- Both inverse real densities cancel, including the one in the conjugated field. -/
theorem sourceIntegrand_pull (M : Sphere ≃ᵐ Sphere) (m₀ : Sphere × Sphere → ℝ)
    (X : Sphere → Vec ℂ) (hj : ∀ z, 0 < J z) (p : Sphere × Sphere) :
    (J p.1 * J p.2) •
      ⟪kernel ℂ (fun q => m₀ (M.symm q.1, M.symm q.2)) (M p.1, M p.2)
        (transportedField M J X (M p.2)), transportedField M J X (M p.1)⟫_ℂ =
      sourceIntegrand M m₀ X p := by
  simp only [transportedField, M.symm_apply_apply]
  rw [cancel_densities _ _ _ (hj p.1) (hj p.2), kernel_inner, inner_embed, inner_embed]
  simp only [M.symm_apply_apply]
  rfl

/-- **Lemma 90.31**, measure transport. The mask and field in the new
coordinates are the same in the admissibility, norm and integral statements. -/
theorem transport_integral (hK : 1 ≤ K) (hJ : Measurable J)
    (hb : ∀ z, (K ^ 2)⁻¹ ≤ J z ∧ J z ≤ K ^ 2)
    (hM : MeasurePreserving M (σ.withDensity fun z => ENNReal.ofReal (J z)) σ)
    (hX : Measurable X) (hx : MemLp X 2 σ) (ht : ∀ z, ⟪embed ℂ (M z), X z⟫_ℂ = 0)
    (hm : Admissible ρ c C (fun p => m₀ (M.symm p.1, M.symm p.2))) :
    Measurable (transportedField M J X) ∧ MemLp (transportedField M J X) 2 σ ∧
    Tangent (transportedField M J X) ∧
    lpNorm (transportedField M J X) 2 σ ^ 2 ≤ K ^ 2 * lpNorm X 2 σ ^ 2 ∧
    Integrable (sourceIntegrand M m₀ X) pairMeasure ∧
    (∫ p, sourceIntegrand M m₀ X p ∂pairMeasure) =
      form (kernel ℂ (fun p => m₀ (M.symm p.1, M.symm p.2)))
        (transportedField M J X) (transportedField M J X) := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hj (z : Sphere) : 0 < J z := lt_of_lt_of_le (by positivity) (hb z).1
  obtain ⟨hz, _, hnorm⟩ := transportedField_norm hK hJ hb hM hX hx
  have hprod := weighted_prod_preserving hJ (fun z => (hj z).le) hM
  have hchange := weighted_transport ((hJ.comp measurable_fst).mul (hJ.comp measurable_snd))
    (fun p => (mul_pos (hj p.1) (hj p.2)).le) hprod (sourceIntegrand M m₀ X)
    (fun p => ⟪kernel ℂ (fun q => m₀ (M.symm q.1, M.symm q.2)) p
      (transportedField M J X p.2), transportedField M J X p.1⟫_ℂ)
    (sourceIntegrand_pull M m₀ X hj)
  exact ⟨measurable_transportedField M hJ hX, hz, transportedField_tangent J ht, hnorm,
    hchange.1.mpr (hm.integrable_kernel_inner hz hz), hchange.2⟩

end Curvature.Angular
