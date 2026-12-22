import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# From square integrals to prefix integrals

Lemma `st:fd119-1:prefix-integral`. The square norms use Lebesgue measure
restricted to the closed or half-open interval and take values in [0,∞].
On each prefix of length at most one, the L¹ norm is at most the L² norm.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Curvature.Optical.NormalizedPhase

/-- The integral over a prefix of length at most one is at most the square norm
on the entire interval. -/
theorem prefix_square {I : Set ℝ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : Icc 0 t ⊆ I)
    {H : ℝ → ℝ} (hc : ContinuousOn H I) (h0 : ∀ s ∈ I, 0 ≤ H s) :
    ENNReal.ofReal (∫ s in (0:ℝ)..t, H s) ≤ eLpNorm H 2 (volume.restrict I) := by
  have hi : IntegrableOn H (Ioc 0 t) :=
    ((hc.mono hs).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] H :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s h =>
      h0 s (hs (Ioc_subset_Icc_self h)))
  rw [intervalIntegral.integral_of_le ht.1,ofReal_integral_eq_lintegral_ofReal hi hn]
  have he : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (H s) = eLpNorm H 1 (volume.restrict (Ioc 0 t)) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s h => ?_
    exact (Real.enorm_of_nonneg (h0 s (hs (Ioc_subset_Icc_self h)))).symm
  have hv : volume.restrict (Ioc 0 t) univ ≤ 1 := by
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
    exact ENNReal.ofReal_le_one.mpr ht.2
  calc
    _ = eLpNorm H 1 (volume.restrict (Ioc 0 t)) := he
    _ ≤ eLpNorm H 2 (volume.restrict (Ioc 0 t)) *
        volume.restrict (Ioc 0 t) univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hi.aestronglyMeasurable
    _ ≤ eLpNorm H 2 (volume.restrict (Ioc 0 t)) * 1 := by
      gcongr
      exact ENNReal.rpow_le_one hv (by norm_num)
    _ = eLpNorm H 2 (volume.restrict (Ioc 0 t)) := mul_one _
    _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans hs) le_rfl)

/-- Lemma `st:fd119-1:prefix-integral`. The endpoint τ may be omitted
and t may be zero. -/
theorem prefix_integral {τ : ℝ} (hτ : 0 < τ ∧ τ ≤ 1) {I : Set ℝ}
    (hI : I = Icc 0 τ ∨ I = Ico 0 τ) {N H₁ H₂ : ℝ → ℝ} (hN : ContinuousOn N I)
    (h₁ : ContinuousOn H₁ I) (h₂ : ContinuousOn H₂ I) (hb : ∀ s ∈ I, N s ∈ Icc (0:ℝ) 2)
    (p₁ : ∀ s ∈ I, 0 ≤ H₁ s) (p₂ : ∀ s ∈ I, 0 ≤ H₂ s) {h : ℝ} (hh : 0 ≤ h)
    (hs : eLpNorm H₁ 2 (volume.restrict I) + eLpNorm H₂ 2 (volume.restrict I) ≤
      ENNReal.ofReal h) {t : ℝ} (ht : t ∈ I) :
    ∫ s in (0:ℝ)..t, N s * (H₁ s + H₂ s) ≤ 2 * h := by
  have hu : I ⊆ Icc 0 τ := by
    rcases hI with rfl | rfl
    exacts [subset_rfl,Ico_subset_Icc_self]
  have hJ : Icc 0 t ⊆ I := by
    rcases hI with rfl | rfl
    · exact Icc_subset_Icc_right ht.2
    · exact fun s h => ⟨h.1,h.2.trans_lt ht.2⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨(hu ht).1,(hu ht).2.trans hτ.2⟩
  have i₁ := (h₁.mono hJ).intervalIntegrable_of_Icc ht'.1 (μ := volume)
  have i₂ := (h₂.mono hJ).intervalIntegrable_of_Icc ht'.1 (μ := volume)
  have n₁ : 0 ≤ ∫ s in (0:ℝ)..t, H₁ s :=
    intervalIntegral.integral_nonneg ht'.1 fun s h => p₁ s (hJ h)
  have n₂ : 0 ≤ ∫ s in (0:ℝ)..t, H₂ s :=
    intervalIntegral.integral_nonneg ht'.1 fun s h => p₂ s (hJ h)
  have hl : (∫ s in (0:ℝ)..t, H₁ s) + ∫ s in (0:ℝ)..t, H₂ s ≤ h := by
    rw [← ENNReal.ofReal_le_ofReal_iff hh,ENNReal.ofReal_add n₁ n₂]
    exact (add_le_add (prefix_square ht' hJ h₁ p₁) (prefix_square ht' hJ h₂ p₂)).trans hs
  calc
    _ ≤ ∫ s in (0:ℝ)..t, 2 * (H₁ s + H₂ s) := by
      refine intervalIntegral.integral_mono_on ht'.1
        (((hN.mul (h₁.add h₂)).mono hJ).intervalIntegrable_of_Icc ht'.1)
        ((i₁.add i₂).const_mul 2) fun s h => ?_
      exact mul_le_mul_of_nonneg_right (hb s (hJ h)).2
        (add_nonneg (p₁ s (hJ h)) (p₂ s (hJ h)))
    _ = 2 * ((∫ s in (0:ℝ)..t, H₁ s) + ∫ s in (0:ℝ)..t, H₂ s) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add i₁ i₂]
    _ ≤ 2 * h := by linarith

end Curvature.Optical.NormalizedPhase
