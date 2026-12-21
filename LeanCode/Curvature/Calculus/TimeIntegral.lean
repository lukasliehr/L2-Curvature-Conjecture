import Curvature.Harmonic.MetricChange.Basic
import Curvature.Wave.Background.Interval
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Integrating chartwise time derivatives in norm

Part 2, Lemma 6.35 (`st:fd006-1:nf-time-integral`). The increment is
integrated pointwise before taking its spatial norm. Neither time slice
of the primitive needs to be in the spatial Lebesgue space.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature.Calculus

open Harmonic (X)

variable {W : Type*} [NormedAddCommGroup W]

private theorem two_square {Y : Type*} [MeasurableSpace Y] (f : Y → W) (μ : Measure Y) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

private theorem integral_square {Y : Type*} [MeasurableSpace Y] [NormedSpace ℝ W]
    {f : Y → W} {μ : Measure Y} (hf : AEStronglyMeasurable f μ) :
    ‖∫ y, f y ∂μ‖ₑ ^ 2 ≤ μ univ * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2) hf
  rw [eLpNorm_one_eq_lintegral_enorm, show 1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal =
    ((2:ℕ) : ℝ)⁻¹ by norm_num] at h
  refine (pow_le_pow_left' ((enorm_integral_le_lintegral_enorm _).trans h) 2).trans_eq ?_
  rw [mul_pow,two_square,ENNReal.rpow_inv_natCast_pow two_ne_zero,mul_comm]

private theorem le_of_square {u v : ℝ≥0∞} (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  have h' := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ ((2:ℕ) : ℝ)⁻¹)
  rwa [ENNReal.pow_rpow_inv_natCast two_ne_zero,ENNReal.pow_rpow_inv_natCast two_ne_zero] at h'

variable [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {A B : ℝ → X → W} {a b s t M : ℝ} {D : Set X} {p : ℝ≥0∞}

private theorem ordered (hD : IsOpen D) (hst : s ≤ t)
    (hA : ContinuousOn (Function.uncurry A) (Icc s t ×ˢ D))
    (hB : ContinuousOn (Function.uncurry B) (Icc s t ×ˢ D))
    (hd : ∀ x ∈ D, ∀ u ∈ Ioo s t, HasDerivAt (fun v => A v x) (B u x) u)
    (hp : p = 2 ∨ p = ⊤) (hM : 0 ≤ M)
    (h : ∀ u ∈ Icc s t, eLpNorm (B u) p (volume.restrict D) ≤ ENNReal.ofReal M) :
    eLpNorm (A t - A s) p (volume.restrict D) ≤ ENNReal.ofReal (M * |t-s|) := by
  haveI := FiniteDimensional.complete ℝ W
  have hc (x) (hx : x ∈ D) : ContinuousOn (fun v => B v x) (Icc s t) :=
    hB.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hu => ⟨hu,hx⟩)
  have he (x) (hx : x ∈ D) : (A t - A s) x = ∫ u in s..t, B u x :=
    (Wave.right_fundamental hst
      (hA.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hu => ⟨hu,hx⟩))
      (hc x hx).integrableOn_Icc fun u hu => (hd x hx u hu).hasDerivWithinAt).symm
  rcases hp with rfl | rfl
  · let μ := (volume : Measure ℝ).restrict (Icc s t)
    let ν := (volume : Measure X).restrict D
    let d := ENNReal.ofReal (t-s)
    have hμ : μ univ = d := by rw [Measure.restrict_apply_univ,Real.volume_Icc]
    let F (z : ℝ × X) := ‖B z.1 z.2‖ₑ ^ 2
    have hm : AEMeasurable F (μ.prod ν) := by
      unfold μ ν
      rw [Measure.prod_restrict]
      exact (hB.aestronglyMeasurable (measurableSet_Icc.prod hD.measurableSet)).enorm.pow_const _
    rw [abs_of_nonneg (sub_nonneg.mpr hst), ENNReal.ofReal_mul hM]
    apply le_of_square
    rw [two_square]
    calc
      _ ≤ ∫⁻ x, d * ∫⁻ u, F (u,x) ∂μ ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
        rw [he x hx,(Wave.interval_bounds hst _).2.1,← hμ]
        exact integral_square ((hc x hx).aestronglyMeasurable measurableSet_Icc)
      _ = d * ∫⁻ u, ∫⁻ x, F (u,x) ∂ν ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_prod_symm F hm,lintegral_prod F hm]
      _ ≤ d * ∫⁻ _u, ENNReal.ofReal M ^ 2 ∂μ := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) d
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        exact (two_square (B u) ν).symm.trans_le (pow_le_pow_left' (h u hu) 2)
      _ = (ENNReal.ofReal M * d) ^ 2 := by
        rw [lintegral_const,hμ,mul_pow,← mul_assoc,mul_comm d,sq d,mul_assoc]
  · rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    rw [he x hx]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hst] at hu
    have hu' := Ioc_subset_Icc_self hu
    exact Harmonic.continuous_bound hD
      (hB.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hu',hy⟩))
      hM (h u hu') hx

/-- This includes the empty spatial domain and coincident times on a
singleton interval. The bound is on the difference, with no free constant. -/
theorem time_integral (hD : IsOpen D)
    (hA : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ D))
    (hB : ContinuousOn (Function.uncurry B) (Icc a b ×ˢ D))
    (hd : ∀ x ∈ D, ∀ u ∈ Ioo a b, HasDerivAt (fun v => A v x) (B u x) u)
    (hp : p = 2 ∨ p = ⊤) (hM : 0 ≤ M)
    (h : ∀ u ∈ Icc a b, MemLp (B u) p (volume.restrict D) ∧
      lpNorm (B u) p (volume.restrict D) ≤ M)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    MemLp (A t - A s) p (volume.restrict D) ∧
    lpNorm (A t - A s) p (volume.restrict D) ≤ M * |t-s| := by
  have h₁ (u) (hu : u ∈ Icc a b) : ContinuousOn (A u) D :=
    hA.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hu,hy⟩)
  have hm : AEStronglyMeasurable (A t - A s) (volume.restrict D) :=
    ((h₁ t ht).sub (h₁ s hs)).aestronglyMeasurable hD.measurableSet
  have ho {y z} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) (hyz : y ≤ z) :
      eLpNorm (A z - A y) p (volume.restrict D) ≤ ENNReal.ofReal (M * |z-y|) := by
    have hi := Icc_subset_Icc hy.1 hz.2
    have hj := Set.prod_mono hi (Subset.refl D)
    apply ordered hD hyz (hA.mono hj) (hB.mono hj)
      (fun x hx u hu => hd x hx u (Ioo_subset_Ioo hy.1 hz.2 hu)) hp hM
    intro u hu
    rw [← ofReal_lpNorm (h u (hi hu)).1]
    exact ENNReal.ofReal_le_ofReal (h u (hi hu)).2
  have hb : eLpNorm (A t - A s) p (volume.restrict D) ≤ ENNReal.ofReal (M * |t-s|) := by
    rcases le_total s t with hst | hts
    · exact ho hs ht hst
    · rw [eLpNorm_sub_comm,abs_sub_comm]
      exact ho ht hs hts
  rw [← toReal_eLpNorm hm]
  exact ⟨⟨hm,hb.trans_lt ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hb⟩

end Curvature.Calculus
