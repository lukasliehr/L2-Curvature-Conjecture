import Curvature.Strichartz.Abstract.Adjoint
import Curvature.Strichartz.Abstract.Interpolation
import Curvature.Strichartz.Abstract.Time

/-!
# The dispersive bound of the adjoint

Assertion (iii) of Lemma `st:strichartz-abs-b:adjoint`. For two regular distinct times the
composition `U(t)U(s)^*` satisfies both endpoint bounds, and the interpolation theorem for the two
simple slices gives the kernel `|t-s|^{-1/2}`. The square identity and the bilinear form of the
time convolution then give the `L^{4/3}` bound of `T^*F`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Curvature.Strichartz.Abstract

open Sobolev (pairing)

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace X] {I : Set ℝ} {μ : I → Measure X} {ν : Measure (I × X)}
    {U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)} {F : I × X → ℂ} {A : Set (I × X)} {J : Set ℝ} {E D : ℝ}

theorem constant_nonneg (B : TwoInputs U E D) :
    0 ≤ strichartzConstant * E ^ (1/2 : ℝ) * D ^ (1/4 : ℝ) :=
  mul_nonneg (mul_nonneg strichartzConstant_pos.le (Real.rpow_nonneg B.energy_nonneg _))
    (Real.rpow_nonneg B.dispersion_nonneg _)

/-- The composition `U(t)U(s)^*` on the common classes of `L¹` and `L²`. -/
def compositionMap (U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)) (t s : I) :
    common (μ s) →ₗ[ℂ] Lp ℂ 2 (μ t) :=
  ((U t).comp (ContinuousLinearMap.adjoint (U s))).toLinearMap ∘ₗ (common (μ s)).subtype

theorem compositionMap_apply (t s : I) (f : common (μ s)) :
    compositionMap U t s f = U t (ContinuousLinearMap.adjoint (U s) (f : Lp ℂ 2 (μ s))) := rfl

theorem composition_energy (B : TwoInputs U E D) (t s : I) (f : common (μ s)) :
    eLpNorm (compositionMap U t s f) 2 (μ t) ≤
      ENNReal.ofReal (E ^ 2) * eLpNorm (f : Lp ℂ 2 (μ s)) 2 (μ s) := by
  have h₁ : ‖U s‖ ≤ E := ContinuousLinearMap.opNorm_le_bound _ B.energy_nonneg (B.energy s)
  have h₂ : ‖ContinuousLinearMap.adjoint (U s) (f : Lp ℂ 2 (μ s))‖ ≤
      E * ‖(f : Lp ℂ 2 (μ s))‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [(adjoint (U s)).1]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  have h₃ : ‖compositionMap U t s f‖ ≤ E ^ 2 * ‖(f : Lp ℂ 2 (μ s))‖ := by
    rw [compositionMap_apply,sq,mul_assoc]
    exact (B.energy t _).trans (mul_le_mul_of_nonneg_left h₂ B.energy_nonneg)
  rw [← Lp.enorm_def,← Lp.enorm_def,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (sq_nonneg E)]
  exact ENNReal.ofReal_le_ofReal h₃

theorem sliceClass_simple (T : TestOn ν F A J) {s : I} (hs : s ∉ infiniteSections μ A) :
    (simpleClass (T.slice s) (T.slice_finite hs) : Lp ℂ 2 (μ s)) = sliceClass μ F s := by
  refine Lp.ext ?_
  filter_upwards [simpleClass_coe (T.slice s) (T.slice_finite hs),
    sliceClass_coe T.measurable fun h => hs (T.infiniteTimes_subset h)] with x h₁ h₂
  rw [h₁,h₂]
  rfl

/-- The interpolated kernel bound at two distinct regular times. -/
theorem slice_dispersion (B : TwoInputs U E D) (T : TestOn ν F A J) {t s : I} (hne : s ≠ t)
    (ht : t ∉ infiniteSections μ A) (hs : s ∉ infiniteSections μ A) :
    ‖pairing ℂ (U t (ContinuousLinearMap.adjoint (U s) (sliceClass μ F s))) (sliceClass μ F t)‖ₑ ≤
      ENNReal.ofReal (E * D ^ (1/2 : ℝ)) * (ENNReal.ofReal (timeKernel t s) *
        sliceNorm μ F (4/3) s) * sliceNorm μ F (4/3) t := by
  have hd : 0 ≤ D * |t.val-s.val|⁻¹ :=
    mul_nonneg B.dispersion_nonneg (inv_nonneg.mpr (abs_nonneg _))
  let g : SimpleFunc X ℂ := (T.slice t).map conj
  have hg : g.FinMeasSupp (μ t) := (T.slice_finite ht).map (map_zero _)
  have h := interpolation_enorm hd (sq_nonneg E) (compositionMap U t s)
    (fun f => (B.dispersion t s hne f f.property).2) (composition_energy B t s)
    (T.slice_finite hs) hg
  have hp : ∫ y, compositionMap U t s (simpleClass (T.slice s) (T.slice_finite hs)) y * g y ∂μ t =
      pairing ℂ (U t (ContinuousLinearMap.adjoint (U s) (sliceClass μ F s)))
        (sliceClass μ F t) := by
    rw [compositionMap_apply,sliceClass_simple T hs,(L2_pairing ℂ _ _).2.2]
    refine integral_congr_ae ?_
    filter_upwards [sliceClass_coe T.measurable fun h => ht (T.infiniteTimes_subset h)] with y hy
    rw [hy]
    exact (RCLike.inner_apply _ _).symm
  have hn : eLpNorm g (4/3) (μ t) = sliceNorm μ F (4/3) t :=
    eLpNorm_congr_norm_ae (.of_forall fun x => RCLike.norm_conj _)
  have hv : t.val ≠ s.val := fun h => hne (Subtype.ext h.symm)
  have hc : (D * |t.val-s.val|⁻¹) ^ (1/2 : ℝ) * (E ^ 2) ^ (1/2 : ℝ) =
      E * D ^ (1/2 : ℝ) * timeKernel t s := by
    rw [timeKernel_of_ne hv,Real.mul_rpow B.dispersion_nonneg (inv_nonneg.mpr (abs_nonneg _)),
      ← Real.sqrt_eq_rpow (E ^ 2),Real.sqrt_sq B.energy_nonneg,Real.rpow_neg (abs_nonneg _),
      Real.inv_rpow (abs_nonneg _)]
    ring
  rw [hp,hn,hc,ENNReal.ofReal_mul (mul_nonneg B.energy_nonneg
    (Real.rpow_nonneg B.dispersion_nonneg _))] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc (ENNReal.ofReal (E * D ^ (1/2 : ℝ)))]
  rfl

/-- The `L^{4/3}` bound of the vector `T^*F`, in extended form. -/
theorem adjoint_bound_enorm (S : Setting I μ ν U) (B : TwoInputs U E D) (T : TestOn ν F A J)
    {w : H} (hw : Represents U ν F w) :
    ‖w‖ₑ ≤ ENNReal.ofReal (strichartzConstant * E ^ (1/2 : ℝ) * D ^ (1/4 : ℝ)) *
      eLpNorm F (4/3) ν := by
  obtain ⟨-,-,hq⟩ := square_identity S T B.energy hw
  have hm := S.measurableSet
  have hp : (4/3 : ℝ≥0∞) = ENNReal.ofReal (4/3) := by
    rw [ENNReal.ofReal_div_of_pos three_pos]; norm_num
  have hb : AEMeasurable (sliceNorm μ F (4/3)) (timeMeasure I) := by
    rw [hp]
    exact S.sliceNorm_aemeasurable (by norm_num) T.measurable
  have hN : (∫⁻ t, sliceNorm μ F (4/3) t ^ (4/3 : ℝ) ∂timeMeasure I) ^ (3/4 : ℝ) =
      eLpNorm F (4/3) ν := by
    rw [hp,S.sliceNorm_integral (by norm_num) T.measurable,← ENNReal.rpow_mul]
    norm_num
  have hn : ∀ᵐ s ∂timeMeasure I, s ∉ infiniteSections μ A := measure_eq_zero_iff_ae_notMem.mp
    (S.infiniteSections_null T.set_measurable T.set_finite).2
  have hd (t : I) : ∀ᵐ s ∂timeMeasure I, s ≠ t := by
    rw [ae_iff]
    simpa using timeMeasure_singleton hm t
  have hk : 0 ≤ E * D ^ (1/2 : ℝ) :=
    mul_nonneg B.energy_nonneg (Real.rpow_nonneg B.dispersion_nonneg _)
  have h₁ (t : I) : ∀ᵐ s ∂timeMeasure I, ‖squareIntegrand U F A t s‖ₑ ≤
      ENNReal.ofReal (E * D ^ (1/2 : ℝ)) * (ENNReal.ofReal (timeKernel t s) *
        sliceNorm μ F (4/3) s) * sliceNorm μ F (4/3) t := by
    filter_upwards [hn,hd t] with s hs hne
    by_cases ht : t ∈ infiniteSections μ A
    · rw [squareIntegrand,if_pos (.inl ht),enorm_zero]
      exact zero_le
    · rw [squareIntegrand,if_neg (not_or.mpr ⟨ht,hs⟩)]
      exact slice_dispersion B T hne ht hs
  have hk₁ (t : I) : AEMeasurable (fun s : I => ENNReal.ofReal (timeKernel t s) *
      sliceNorm μ F (4/3) s) (timeMeasure I) :=
    ((kernel_measurable (E := ℝ) (1/2)).comp
      (measurable_const.sub measurable_subtype_coe)).ennreal_ofReal.aemeasurable.mul hb
  have h₂ (t : I) : ‖∫ s, squareIntegrand U F A t s ∂timeMeasure I‖ₑ ≤
      ENNReal.ofReal (E * D ^ (1/2 : ℝ)) * (sliceNorm μ F (4/3) t *
        ∫⁻ s, ENNReal.ofReal (timeKernel t s) * sliceNorm μ F (4/3) s ∂timeMeasure I) := by
    refine ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae (h₁ t))).trans_eq ?_
    rw [lintegral_mul_const'' _ ((hk₁ t).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    ring
  have h₃ : ‖w‖ₑ ^ 2 ≤ ENNReal.ofReal (E * D ^ (1/2 : ℝ)) * (ENNReal.ofReal timeCost *
      (eLpNorm F (4/3) ν * eLpNorm F (4/3) ν)) := by
    have hw₂ : ‖w‖ₑ ^ 2 = ‖((‖w‖ ^ 2 : ℝ) : ℂ)‖ₑ := by
      rw [← ofReal_norm ((‖w‖ ^ 2 : ℝ) : ℂ),Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    rw [hw₂,hq]
    refine ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono h₂)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ((time_form S.interval hb).trans_eq ?_) _
    rw [hN]
  have hc : (strichartzConstant * E ^ (1/2 : ℝ) * D ^ (1/4 : ℝ)) ^ 2 =
      E * D ^ (1/2 : ℝ) * timeCost := by
    rw [mul_pow,mul_pow,strichartzConstant_sq,← Real.rpow_natCast (E ^ (1/2 : ℝ)),
      ← Real.rpow_natCast (D ^ (1/4 : ℝ)),← Real.rpow_mul B.energy_nonneg,
      ← Real.rpow_mul B.dispersion_nonneg]
    norm_num
    ring
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (h₃.trans_eq ?_)
  rw [mul_pow,← ENNReal.ofReal_pow (constant_nonneg B),hc,ENNReal.ofReal_mul hk]
  ring

/-- Assertion (iii) of the adjoint estimate. -/
theorem adjoint_bound (S : Setting I μ ν U) (B : TwoInputs U E D) (T : TestOn ν F A J)
    {w : H} (hw : Represents U ν F w) :
    ‖w‖ ≤ strichartzConstant * E ^ (1/2 : ℝ) * D ^ (1/4 : ℝ) * (eLpNorm F (4/3) ν).toReal := by
  have hp : (4/3 : ℝ≥0∞) = ENNReal.ofReal (4/3) := by
    rw [ENNReal.ofReal_div_of_pos three_pos]; norm_num
  have hf : eLpNorm F (4/3) ν ≠ ⊤ := by
    have h := ((S.test_slices ⟨A,J,T⟩).1 (4/3) (by norm_num)).2
    rw [S.sliceNorm_integral (by norm_num) T.measurable,← hp] at h
    intro ht
    rw [ht,ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact lt_irrefl _ h
  have h₀ := constant_nonneg B
  have h := adjoint_bound_enorm S B T hw
  rw [← ENNReal.ofReal_toReal hf,← ENNReal.ofReal_mul h₀,← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h₀ ENNReal.toReal_nonneg)).mp h

end Curvature.Strichartz.Abstract
