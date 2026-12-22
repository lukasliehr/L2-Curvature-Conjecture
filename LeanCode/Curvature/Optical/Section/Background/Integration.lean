import Curvature.Measure.Coarea.Background.Volume
import Curvature.Optical.Section.HolderLengths
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration background for sections of a null slab

Items (3), (5) and (6) of `st:short-null:retained-cuts:background`. The exponents in the
bilinear Hölder inequality are arbitrary in `[0,∞]`. The increment formula takes values in
a real Banach space and only uses the derivative at interior points.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace Curvature.Optical.Section.Background

section Products

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)

/-- Item (3), integration in the given order. Only the inner measure has to be s-finite. -/
theorem tonelli [SFinite ν] :
    (∀ F : X × Y → ℝ≥0∞, Measurable F → Measurable fun x => ∫⁻ y, F (x,y) ∂ν) ∧
    ∀ F : X × Y → ℝ≥0∞, AEMeasurable F (μ.prod ν) →
      ∫⁻ z, F z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, F (x,y) ∂ν ∂μ :=
  ⟨fun _ hF => hF.lintegral_prod_right', fun F hF => lintegral_prod F hF⟩

/-- Item (3), the reverse order. -/
theorem tonelli_symm [SFinite μ] [SFinite ν] :
    (∀ F : X × Y → ℝ≥0∞, Measurable F → Measurable fun y => ∫⁻ x, F (x,y) ∂μ) ∧
    ∀ F : X × Y → ℝ≥0∞, AEMeasurable F (μ.prod ν) →
      ∫⁻ z, F z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, F (x,y) ∂μ ∂ν :=
  ⟨fun _ hF => hF.lintegral_prod_left', fun F hF => lintegral_prod_symm F hF⟩

/-- Item (3), Lebesgue measure in split coordinates and its restriction to a product of
Borel sets. The restricted factors are σ-finite, hence s-finite. -/
theorem split_volume (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (Coarea.coordinateSplit ι κ) volume (volume.prod volume) ∧
    ∀ (S : Set (EuclideanSpace ℝ ι)) (T : Set (EuclideanSpace ℝ κ)),
      MeasurableSet S → MeasurableSet T →
      MeasurePreserving (Coarea.coordinateSplit ι κ)
        (volume.restrict (Coarea.coordinateSplit ι κ ⁻¹' (S ×ˢ T)))
        ((volume.restrict S).prod (volume.restrict T)) ∧
      SigmaFinite (volume.restrict S) ∧ SigmaFinite (volume.restrict T) ∧
      SFinite (volume.restrict S) ∧ SFinite (volume.restrict T) :=
  ⟨Coarea.coordinate_volume ι κ, fun _ _ hS hT =>
    ⟨Coarea.coordinate_volume_restrict hS hT, inferInstance, inferInstance, inferInstance,
      inferInstance⟩⟩

/-- Item (3), Fatou's inequality for a sequence. -/
theorem fatou {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    ∫⁻ x, liminf (fun n => f n x) atTop ∂μ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le hf

end Products

section Holder

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {p q r : ℝ≥0∞}

/-- Item (5), Hölder's inequality for a continuous pairing. Its value is again a.e. strongly
measurable. -/
theorem holder {b : E₁ × E₂ → E₃} (hb : Continuous b) {f : X → E₁} {g : X → E₂}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (c : ℝ≥0)
    (h : ∀ᵐ x ∂μ, ‖b (f x,g x)‖ ≤ c * ‖f x‖ * ‖g x‖) (he : p⁻¹ + q⁻¹ = r⁻¹) :
    AEStronglyMeasurable (fun x => b (f x,g x)) μ ∧
      eLpNorm (fun x => b (f x,g x)) r μ ≤ c * eLpNorm f p μ * eLpNorm g q μ :=
  have : ENNReal.HolderTriple p q r := (ENNReal.holderTriple_iff p q r).mpr he
  ⟨hb.comp_aestronglyMeasurable (hf.prodMk hg),
    eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hf hg (fun a b' => b (a,b')) c h⟩

/-- Item (5) for products of real or complex functions, with constant one. -/
theorem holder_mul {𝕜 : Type*} [RCLike 𝕜] {f g : X → 𝕜} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (he : p⁻¹ + q⁻¹ = r⁻¹) :
    eLpNorm (fun x => f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have : ENNReal.HolderTriple p q r := (ENNReal.holderTriple_iff p q r).mpr he
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := p) (q := q) (r := r) hf hg
    (fun a b : 𝕜 => a * b) 1 (.of_forall fun x => (norm_mul_le _ _).trans_eq (by simp))
  simpa only [ENNReal.coe_one, one_mul] using h

/-- Item (5) for the lengths of a contraction. For exponents at least one and finite input
norms see `Section.holder_lengths`. -/
theorem holder_contraction {w a b₀ : X → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b₀ μ) (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (h : ∀ᵐ x ∂μ, w x ≤ a x * b₀ x) (he : p⁻¹ + q⁻¹ = r⁻¹) :
    eLpNorm w r μ ≤ eLpNorm a p μ * eLpNorm b₀ q μ := by
  have hm : eLpNorm w r μ ≤ eLpNorm (fun x => a x * b₀ x) r μ := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [hw, h] with x hx hh
    rw [Real.norm_of_nonneg hx, Real.norm_of_nonneg (hx.trans hh)]
    exact hh
  exact hm.trans (holder_mul (𝕜 := ℝ) ha hb he)

/-- Item (5), the criterion for integrability of the norm. -/
theorem integrable_norm {f : X → E₁} (hf : AEStronglyMeasurable f μ)
    (h : eLpNorm f 1 μ < ⊤) : Integrable (fun x => ‖f x‖) μ :=
  (memLp_one_iff_integrable.mp ⟨hf, h⟩).norm

/-- Item (5), Bochner integrability in a real Banach space. The second part is the same
criterion for a complex Banach space with its underlying real structure. -/
theorem bochner :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : X → E},
      AEStronglyMeasurable f μ → eLpNorm f 1 μ < ⊤ →
      Integrable f μ ∧ ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ) ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : X → E},
      AEStronglyMeasurable f μ → eLpNorm f 1 μ < ⊤ →
      letI := NormedSpace.complexToReal (E := E)
      Integrable f μ ∧ ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
  ⟨fun hf h => ⟨memLp_one_iff_integrable.mp ⟨hf, h⟩, norm_integral_le_integral_norm _⟩,
    fun hf h => ⟨memLp_one_iff_integrable.mp ⟨hf, h⟩, norm_integral_le_integral_norm _⟩⟩

/-- Item (6), the two triangle inequalities. -/
theorem minkowski {f g : X → E₁} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hp : 1 ≤ p) :
    eLpNorm (f + g) p μ ≤ eLpNorm f p μ + eLpNorm g p μ := eLpNorm_add_le hf hg hp

theorem reverse_triangle {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y

end Holder

section Increment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {f g : ℝ → E}

/-- Item (5), the increment formula with a derivative at interior points only. The case
`a = b` is included, and both sides are then zero. -/
theorem increment [CompleteSpace E] (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, g x = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf hd hg

/-- Item (5), the `C¹` application. The derivative extends continuously to the closed
interval, and this extension is integrable. The increment is bounded by the integral of the
norm. -/
theorem increment_closed [CompleteSpace E] (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    IntervalIntegrable g volume a b ∧ ∫ x in a..b, g x = f b - f a ∧
      ‖f b - f a‖ ≤ ∫ x in Ioc a b, ‖g x‖ := by
  have hi : IntervalIntegrable g volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  have he := increment hab hf hd hi
  refine ⟨hi, he, ?_⟩
  rw [← he, intervalIntegral.integral_of_le hab]
  exact norm_integral_le_integral_norm _

/-- Item (5). Continuity on `[a,b]` and the derivatives at interior points do not depend on
the values assigned outside the interval. -/
theorem arbitrary_outside {F : ℝ → E} (he : EqOn F f (Icc a b)) :
    (ContinuousOn F (Icc a b) ↔ ContinuousOn f (Icc a b)) ∧
    ∀ x ∈ Ioo a b, ∀ v : E, HasDerivAt F v x ↔ HasDerivAt f v x :=
  ⟨continuousOn_congr he, fun _ hx _ => Filter.EventuallyEq.hasDerivAt_iff
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) he)⟩

end Increment

end Curvature.Optical.Section.Background
