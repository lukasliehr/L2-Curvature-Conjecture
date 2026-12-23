import Curvature.ProductSlab.Regions.Levels
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth cutoffs at a level

For `st:improve1:fixed:regions`. The cutoffs `θ_h(z) = 1 - σ((z-c)/h)` decrease from one at `z ≤ c`
to zero at `z ≥ c+h`. As `h → 0`, the integrals of `θ_h(w)f` tend to those over `{w ≤ c}`. By the
coarea formula the integrals of `-θ_h'(w)f` are means of fluxes through the levels in `[c,c+h]`, so
they tend to the flux of `|∇w|⁻¹f` through `{w = c}`.
-/

open Filter Set MeasureTheory Manifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.ProductSlab.Regions

/-- The derivative of the smooth transition, a bump on `[0,1]`. -/
def bump (y : ℝ) : ℝ := deriv Real.smoothTransition y

theorem bump_continuous : Continuous bump :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

theorem bump_nonneg (y : ℝ) : 0 ≤ bump y := Real.smoothTransition.monotone.deriv_nonneg

theorem bump_zero {y : ℝ} (hy : y ∉ Icc (0:ℝ) 1) : bump y = 0 := by
  rcases lt_or_ge y 0 with h | h
  · have h₁ : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with x hx using Real.smoothTransition.zero_of_nonpos hx.le
    exact h₁.deriv_eq.trans (deriv_const _ _)
  · have h₁ : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (not_le.mp fun h' => hy ⟨h,h'⟩)] with x hx
        using Real.smoothTransition.one_of_one_le hx.le
    exact h₁.deriv_eq.trans (deriv_const _ _)

theorem bump_integral : ∫ y in (0:ℝ)..1, bump y = 1 := by
  have h := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1) Real.smoothTransition
    (f' := bump) rfl (fun x _ => (Real.smoothTransition.contDiff (n := 1)).differentiable
      one_ne_zero x) bump_continuous.continuousOn
  rwa [Real.smoothTransition.one,Real.smoothTransition.zero,sub_zero] at h

/-- The cutoff at the level c with the width h. -/
def cutoff (c h z : ℝ) : ℝ := 1 - Real.smoothTransition ((z - c) / h)

theorem cutoff_smooth (c h : ℝ) : ContDiff ℝ ∞ (cutoff c h) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const h))

theorem cutoff_deriv (c h z : ℝ) :
    HasDerivAt (cutoff c h) (-(h⁻¹ * bump ((z - c) / h))) z := by
  have h₁ := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((z - c) / h)).hasDerivAt.comp z (((hasDerivAt_id z).sub_const c).div_const h)
  refine (h₁.const_sub 1).congr_deriv ?_
  rw [bump,one_div,mul_comm]

theorem cutoff_abs (c h z : ℝ) : |cutoff c h z| ≤ 1 := by
  have h₁ := Real.smoothTransition.nonneg ((z - c) / h)
  have h₂ := Real.smoothTransition.le_one ((z - c) / h)
  rw [cutoff,abs_le]
  constructor <;> linarith

/-- The cutoffs tend to the indicator of `z ≤ c`. -/
theorem cutoff_tendsto (c z : ℝ) :
    Tendsto (fun h => cutoff c h z) (𝓝[>] 0) (𝓝 ((Iic c).indicator (fun _ => 1) z)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hz : z ≤ c
  · filter_upwards [self_mem_nhdsWithin] with h hh
    rw [indicator_of_mem (mem_Iic.mpr hz),cutoff,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (le_of_lt hh)),sub_zero]
  · have hz' : 0 < z - c := sub_pos.mpr (not_le.mp hz)
    filter_upwards [Ioc_mem_nhdsGT hz'] with h hh
    rw [indicator_of_notMem (show z ∉ Iic c from hz),cutoff,
      Real.smoothTransition.one_of_one_le ((one_le_div hh.1).mpr hh.2),sub_self]

/-- The integrals with the cutoffs tend to the integral over the sublevel. -/
theorem integral_cutoff {α : Type*} [MeasurableSpace α] {μ : Measure α} {w f : α → ℝ} {A : Set α}
    (hw : AEStronglyMeasurable w μ) (hf : Integrable f μ) (c : ℝ) (hA : MeasurableSet A)
    (hAw : ∀ᵐ p ∂μ, p ∈ A ↔ w p ≤ c) :
    Tendsto (fun h => ∫ p, cutoff c h (w p) * f p ∂μ) (𝓝[>] 0) (𝓝 (∫ p in A, f p ∂μ)) := by
  rw [← integral_indicator hA]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖)
    (.of_forall fun h => ((cutoff_smooth c h).continuous.comp_aestronglyMeasurable hw).mul hf.1)
    (.of_forall fun h => .of_forall fun p => ?_) hf.norm ?_
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_abs c h (w p))
  · filter_upwards [hAw] with p hp
    have h₁ : A.indicator f p = (Iic c).indicator (fun _ => 1) (w p) * f p := by
      by_cases h : w p ≤ c
      · rw [indicator_of_mem (mem_Iic.mpr h),indicator_of_mem (hp.mpr h),one_mul]
      · rw [indicator_of_notMem (show w p ∉ Iic c from h),
          indicator_of_notMem fun h' => h (hp.mp h'),zero_mul]
    rw [h₁]
    exact (cutoff_tendsto c (w p)).mul_const (f p)

/-- The means of a continuous function m over `[c,c+h]` tend to `m c`. -/
theorem mean_tendsto {m : ℝ → ℝ} (hm : Continuous m) (c : ℝ) :
    Tendsto (fun h => ∫ z, h⁻¹ * bump ((z - c) / h) * m z) (𝓝[>] 0) (𝓝 (m c)) := by
  have h₁ : Continuous fun h : ℝ => ∫ y in (0:ℝ)..1, bump y * m (h * y + c) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((bump_continuous.comp continuous_snd).mul (hm.comp
        ((continuous_fst.mul continuous_snd).add continuous_const))) 0 1
  have h₂ : ∫ y in (0:ℝ)..1, bump y * m (0 * y + c) = m c := by
    simp only [zero_mul,zero_add]
    rw [intervalIntegral.integral_mul_const,bump_integral,one_mul]
  refine (h₂ ▸ (h₁.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh₀ : h ≠ 0 := ne_of_gt hh
  let g (z : ℝ) : ℝ := h⁻¹ * bump ((z - c) / h) * m z
  have h₃ : ∫ y, g (h * y + c) = |h⁻¹| * ∫ z, g z := by
    rw [Measure.integral_comp_mul_left (fun z => g (z + c)) h,integral_add_right_eq_self g c,
      smul_eq_mul]
  have h₄ (y : ℝ) : g (h * y + c) = h⁻¹ * (bump y * m (h * y + c)) := by
    simp only [g,add_sub_cancel_right,mul_div_cancel_left₀ y hh₀,mul_assoc]
  simp only [h₄] at h₃
  rw [integral_const_mul,abs_of_pos (inv_pos.mpr hh)] at h₃
  refine Eq.trans ?_ (mul_left_cancel₀ (inv_ne_zero hh₀) h₃)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [bump_zero hy,zero_mul]

end Curvature.ProductSlab.Regions

namespace Curvature.ProductSlab.NormalProduct.OpticalFunction

open Regions (bump bump_continuous bump_nonneg mean_tendsto)

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {P : NormalProduct E M} {Q : P.OpticalFunction} {r s : ℝ}
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    {F : ℝ × M → ℝ} {K : Set (ℝ × M)}

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- The lapse `|∇w|⁻¹` is continuous on the product. -/
theorem lapse_strip (hr : 0 ≤ r) (hs : s ≤ P.S) :
    ContinuousOn (TransportCap.lapse P.slab Q.w) (Icc r s ×ˢ univ) :=
  Q.regular.lapse_continuous.mono (prod_mono_left (Icc_subset_Icc hr hs))

/-- Integration over the levels for a nonnegative function with compact support. -/
theorem integral_levels (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ P.S) (hK : IsCompact K)
    (hKs : K ⊆ Icc r s ×ˢ univ) (hF : ContinuousOn F (Icc r s ×ˢ univ))
    (h₀ : ∀ p ∉ K, F p = 0) (h₁ : ∀ p, 0 ≤ F p) {η : ℝ → ℝ} (hη : Continuous η)
    (hη₀ : ∀ z, 0 ≤ η z) :
    ∫ p in Icc r s ×ˢ univ, η (Q.w p) * F p ∂P.dV =
      ∫ z, η z * ∫ p, TransportCap.lapse P.slab Q.w p * F p ∂Q.faceMeasure z r s := by
  let b := TransportCap.lapse P.slab Q.w
  have hb (p : ℝ × M) : 0 ≤ b p := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hG : ContinuousOn (fun p => b p * F p) (Icc r s ×ˢ univ) := (lapse_strip hr hs).mul hF
  have hG₀ (p) (hp : p ∉ K) : b p * F p = 0 := by rw [h₀ p hp,mul_zero]
  have hw : ContinuousOn (fun p => η (Q.w p) * F p) (Icc r s ×ˢ univ) :=
    (hη.comp_continuousOn (Q.continuousOn.mono (prod_mono_left (Icc_subset_Icc hr hs)))).mul hF
  have hm : Continuous fun z => ∫ p, b p * F p ∂Q.faceMeasure z r s :=
    flux_continuous hr hrs.le hs hK hKs hG hG₀ fun p => mul_nonneg (hb p) (h₁ p)
  have hf := (measurable_of_strip hKs hw fun p hp => by rw [h₀ p hp,mul_zero]).ennreal_ofReal
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => mul_nonneg (hη₀ _) (h₁ p))
      (hw.aestronglyMeasurable (measurableSet_Icc.prod .univ)),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => mul_nonneg (hη₀ z)
      (integral_nonneg fun p => mul_nonneg (hb p) (h₁ p))) (hη.mul hm).aestronglyMeasurable,
    Q.coarea_faceMeasure hr hs hf]
  refine congrArg ENNReal.toReal (lintegral_congr fun z => ?_)
  rw [ENNReal.ofReal_mul (hη₀ z),ofReal_integral_eq_lintegral_ofReal
    (integrable_flux hr hs hK hKs hG hG₀ z) (.of_forall fun p => mul_nonneg (hb p) (h₁ p)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Q.faceMeasure_ae hr hrs hs z] with p hp
  rw [hp.2,ENNReal.ofReal_mul (hη₀ z),ENNReal.ofReal_mul (hb p),mul_assoc,
    mul_comm (ENNReal.ofReal (F p))]

/-- **The means over the levels in `[c,c+h]` tend to the flux through `{w = c}`.** -/
theorem flux_limit (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ P.S) (hK : IsCompact K)
    (hKs : K ⊆ Icc r s ×ˢ univ) (hF : ContinuousOn F (Icc r s ×ˢ univ))
    (h₀ : ∀ p ∉ K, F p = 0) (c : ℝ) :
    Tendsto (fun h => ∫ p in Icc r s ×ˢ univ, h⁻¹ * bump ((Q.w p - c) / h) * F p ∂P.dV) (𝓝[>] 0)
      (𝓝 (∫ p, TransportCap.lapse P.slab Q.w p * F p ∂Q.faceMeasure c r s)) := by
  have h₁ {G : ℝ × M → ℝ} (hG : ContinuousOn G (Icc r s ×ˢ univ)) (hG₀ : ∀ p ∉ K, G p = 0)
      (hG₁ : ∀ p, 0 ≤ G p) : Tendsto (fun h => ∫ p in Icc r s ×ˢ univ,
        h⁻¹ * bump ((Q.w p - c) / h) * G p ∂P.dV) (𝓝[>] 0)
          (𝓝 (∫ p, TransportCap.lapse P.slab Q.w p * G p ∂Q.faceMeasure c r s)) := by
    refine (mean_tendsto (m := fun z => ∫ p, TransportCap.lapse P.slab Q.w p * G p
      ∂Q.faceMeasure z r s) (flux_continuous hr hrs.le hs hK hKs ((lapse_strip hr hs).mul hG)
        (fun p hp => by rw [hG₀ p hp,mul_zero]) fun p => mul_nonneg
          (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hG₁ p)) c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (integral_levels hr hrs hs hK hKs hG hG₀ hG₁ (η := fun z => h⁻¹ * bump ((z - c) / h))
      (continuous_const.mul (bump_continuous.comp ((continuous_id.sub continuous_const).div_const
        h))) fun z => mul_nonneg (inv_nonneg.mpr (le_of_lt hh)) (bump_nonneg _)).symm
  have hp : ContinuousOn (fun p => max (F p) 0) (Icc r s ×ˢ univ) := hF.sup continuousOn_const
  have hn : ContinuousOn (fun p => max (-F p) 0) (Icc r s ×ˢ univ) := hF.neg.sup continuousOn_const
  have hp₀ (p) (h : p ∉ K) : max (F p) 0 = 0 := by rw [h₀ p h,max_self]
  have hn₀ (p) (h : p ∉ K) : max (-F p) 0 = 0 := by rw [h₀ p h,neg_zero,max_self]
  have h₂ (p) : F p = max (F p) 0 - max (-F p) 0 := (max_zero_sub_max_neg_zero_eq_self _).symm
  have hi {G : ℝ × M → ℝ} (hG : ContinuousOn G (Icc r s ×ˢ univ)) (hG₀ : ∀ p ∉ K, G p = 0)
      (h : ℝ) : IntegrableOn (fun p => h⁻¹ * bump ((Q.w p - c) / h) * G p) (Icc r s ×ˢ univ)
        P.dV := by
    refine (Region.mk r s hr hrs hs none).integrable_strip ((continuousOn_const.mul
      (bump_continuous.comp_continuousOn (((Q.continuousOn.mono (prod_mono_left
        (Icc_subset_Icc hr hs))).sub continuousOn_const).div_const h))).mul hG) hK
          fun p _ hp => by rw [hG₀ p hp,mul_zero]
  have hj {G : ℝ × M → ℝ} (hG : ContinuousOn G (Icc r s ×ˢ univ)) (hG₀ : ∀ p ∉ K, G p = 0) :
      Integrable (fun p => TransportCap.lapse P.slab Q.w p * G p) (Q.faceMeasure c r s) :=
    integrable_flux hr hs hK hKs ((lapse_strip hr hs).mul hG)
      (fun p hp => by simp only [Pi.mul_apply,hG₀ p hp,mul_zero]) c
  have h₃ : ∫ p, TransportCap.lapse P.slab Q.w p * F p ∂Q.faceMeasure c r s =
      (∫ p, TransportCap.lapse P.slab Q.w p * max (F p) 0 ∂Q.faceMeasure c r s) -
        ∫ p, TransportCap.lapse P.slab Q.w p * max (-F p) 0 ∂Q.faceMeasure c r s := by
    rw [← integral_sub (hj hp hp₀) (hj hn hn₀)]
    exact integral_congr_ae (.of_forall fun p => (congrArg _ (h₂ p)).trans (mul_sub _ _ _))
  rw [h₃]
  refine ((h₁ hp hp₀ fun p => le_max_right _ _).sub (h₁ hn hn₀ fun p => le_max_right _ _)).congr
    fun h => ?_
  rw [← integral_sub (hi hp hp₀ h) (hi hn hn₀ h)]
  exact integral_congr_ae (.of_forall fun p =>
    (mul_sub _ _ _).symm.trans (congrArg _ (h₂ p).symm))

end Curvature.ProductSlab.NormalProduct.OpticalFunction
