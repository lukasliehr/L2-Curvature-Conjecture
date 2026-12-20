import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Integral Minkowski inequality for nonnegative kernels

The scalar calculation in Lemma 4.13 (`st:fm004-1:mixed-integral`).
Truncate the $p$-th power on finite-measure sets before testing against
the dual power. This permits division only by a finite nonzero factor.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Fourier

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

private theorem dual_power {p q : ℝ} (h : p.HolderConjugate q) {A M : ℝ≥0∞}
    (hA : A < ∞) (hb : A ≤ M * A ^ (1 / q)) : A ^ (1 / p) ≤ M := by
  have hp := zero_lt_one.trans (Real.holderConjugate_iff.mp h).1
  have hq := zero_lt_one.trans (Real.holderConjugate_iff.mp h.symm).1
  rcases eq_or_lt_of_le (zero_le : 0 ≤ A) with he | ha
  · rw [← he, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have ht := ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / q) hA.ne
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos ha hA.ne).ne' ht).mp
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    one_div, one_div, h.inv_add_inv_eq_one, ENNReal.rpow_one]
  simpa only [one_div] using hb

/-- Dual-power estimate for any minorant with finite $p$-th power integral. -/
private theorem test_minorant [SFinite μ] [SFinite ν] {p : ℝ} (hp : 1 < p)
    {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν))
    {v : X → ℝ≥0∞} (hv : AEMeasurable v μ)
    (hle : ∀ x, v x ≤ ∫⁻ y, f (x,y) ∂ν) (hi : (∫⁻ x, v x ^ p ∂μ) < ∞) :
    (∫⁻ x, v x ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ y, (∫⁻ x, f (x,y) ^ p ∂μ) ^ (1 / p) ∂ν := by
  let q := Real.conjExponent p
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let g (x : X) := v x ^ (p - 1)
  have hg : AEMeasurable g μ := hv.pow_const _
  have hid (x : X) : v x ^ p = v x * g x := by
    unfold g
    nth_rw 1 [show p = 1 + (p - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hp.le), ENNReal.rpow_one]
  have hprod : AEMeasurable (fun z : X × Y => f z * g z.1) (μ.prod ν) :=
    hf.mul hg.comp_fst
  have hnorm : AEMeasurable (fun y => (∫⁻ x, f (x,y) ^ p ∂μ) ^ (1 / p)) ν :=
    (hf.pow_const p).lintegral_prod_left'.pow_const _
  apply dual_power hc hi
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, f (x,y) ∂ν) * g x ∂μ :=
      lintegral_mono fun x => (hid x).le.trans (mul_le_mul_left (hle x) _)
    _ = ∫⁻ z, f z * g z.1 ∂μ.prod ν := by
      rw [lintegral_prod _ hprod]
      refine lintegral_congr_ae ?_
      filter_upwards [hf.aestronglyMeasurable.prodMk_left] with x hx
      exact (lintegral_mul_const'' (g x) hx.aemeasurable).symm
    _ ≤ ∫⁻ y, (∫⁻ x, f (x,y) ^ p ∂μ) ^ (1 / p) * (∫⁻ x, v x ^ p ∂μ) ^ (1 / q) ∂ν := by
      rw [lintegral_prod_symm _ hprod]
      refine lintegral_mono_ae ?_
      filter_upwards [hf.aestronglyMeasurable.prodMk_right] with y hy
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hy.aemeasurable hg
      simpa only [Pi.mul_apply, g, ← ENNReal.rpow_mul, hc.sub_one_mul_conj] using hh
    _ = _ := lintegral_mul_const'' _ hnorm

private def truncatedPower (μ : Measure X) [SigmaFinite μ]
    (w : X → ℝ≥0∞) (n : ℕ) : X → ℝ≥0∞ :=
  (spanningSets μ n).indicator fun x => min (w x) (n : ℝ≥0∞)

section

variable [SigmaFinite μ] {w : X → ℝ≥0∞}

private theorem truncatedPower_le (w : X → ℝ≥0∞) (n : ℕ) (x : X) :
    truncatedPower μ w n x ≤ w x := by
  by_cases hx : x ∈ spanningSets μ n
  · rw [truncatedPower, indicator_of_mem hx]
    exact min_le_left _ _
  · simp [truncatedPower, hx]

private theorem truncatedPower_finite (w : X → ℝ≥0∞) (n : ℕ) :
    (∫⁻ x, truncatedPower μ w n x ∂μ) < ∞ := by
  have h : (∫⁻ x, truncatedPower μ w n x ∂μ) ≤
      ∫⁻ x, (spanningSets μ n).indicator (fun _ => (n : ℝ≥0∞)) x ∂μ := by
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ spanningSets μ n <;> simp [truncatedPower, hx]
  rw [lintegral_indicator_const (measurableSet_spanningSets μ n)] at h
  exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (measure_spanningSets_lt_top μ n))

private theorem truncatedPower_integral (hw : AEMeasurable w μ) :
    (∫⁻ x, w x ∂μ) = ⨆ n, ∫⁻ x, truncatedPower μ w n x ∂μ := by
  have hm (n) : AEMeasurable (truncatedPower μ w n) μ :=
    (hw.min aemeasurable_const).indicator (measurableSet_spanningSets μ n)
  have hmono (x : X) : Monotone (fun n => truncatedPower μ w n x) := by
    intro m n h
    by_cases hx : x ∈ spanningSets μ m
    · simp only [truncatedPower, indicator_of_mem hx,
        indicator_of_mem (monotone_spanningSets μ h hx)]
      exact min_le_min le_rfl (Nat.cast_le.mpr h)
    · simp [truncatedPower, hx]
  have he (x : X) : w x = ⨆ n, truncatedPower μ w n x := by
    refine le_antisymm ?_ (iSup_le fun n => truncatedPower_le w n x)
    obtain ⟨k, hk⟩ := mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ mem_univ x)
    have hw' : w x = ⨆ n : ℕ, w x ⊓ (n : ℝ≥0∞) := by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    rw [hw']
    refine iSup_le fun n => le_iSup_of_le (max k n) ?_
    rw [truncatedPower, indicator_of_mem (monotone_spanningSets μ (le_max_left k n) hk)]
    exact min_le_min le_rfl (Nat.cast_le.mpr (le_max_right k n))
  rw [← lintegral_iSup' hm (.of_forall hmono)]
  exact lintegral_congr he

/-- Minkowski's integral inequality, including $p=1$ and infinite right side. -/
theorem lintegral_minkowski [SFinite ν] {p : ℝ} (hp : 1 ≤ p) {f : X × Y → ℝ≥0∞}
    (hf : AEMeasurable f (μ.prod ν)) :
    (∫⁻ x, (∫⁻ y, f (x,y) ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, f (x,y) ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases hp.eq_or_lt with he | hp
  · subst p
    simp only [one_div, inv_one, ENNReal.rpow_one]
    exact (lintegral_prod _ hf).symm.trans (lintegral_prod_symm _ hf) |>.le
  have hpos := zero_lt_one.trans hp
  let w (x : X) := ∫⁻ y, f (x,y) ∂ν
  have hw : AEMeasurable w μ := hf.lintegral_prod_right'
  apply (ENNReal.rpow_le_rpow_iff hpos).mp
  rw [one_div, ENNReal.rpow_inv_rpow hpos.ne', truncatedPower_integral (hw.pow_const p)]
  refine iSup_le fun n => ?_
  let t := truncatedPower μ (fun x => w x ^ p) n
  have ht : AEMeasurable t μ :=
    ((hw.pow_const p).min aemeasurable_const).indicator (measurableSet_spanningSets μ n)
  let v (x : X) := t x ^ p⁻¹
  have he (x : X) : v x ^ p = t x := ENNReal.rpow_inv_rpow hpos.ne' _
  have hle (x) : v x ≤ w x :=
    (ENNReal.rpow_le_rpow_iff hpos).mp ((he x).le.trans (truncatedPower_le _ n x))
  have hi : (∫⁻ x, v x ^ p ∂μ) < ∞ := by
    simp only [he]
    exact truncatedPower_finite _ _
  have h := ENNReal.rpow_le_rpow (test_minorant hp hf (ht.pow_const _) hle hi) hpos.le
  simpa only [one_div, ENNReal.rpow_inv_rpow hpos.ne', he, t] using h

end
end Curvature.Fourier
