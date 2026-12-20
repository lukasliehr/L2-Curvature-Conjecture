import Curvature.Extension.Radial.ShellSeries
import Curvature.Extension.Radial.ShellBounds
import Curvature.Sobolev.LocalTools
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Local convergence of weighted convolution sums

`sc:ce-radial:first-order`. The summable absolute majorant obtained on
shells stays square integrable on each compact set after division by
the positive continuous weight. The same majorant controls every tail.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Extension.Radial

open Curvature.Extension.Classical (p)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] in
theorem local_square_series {g : ℕ → X → E} (hm : ∀ j, AEStronglyMeasurable (g j) volume)
    (hs : ∀ᵐ x, Summable (fun j => ‖g j x‖))
    {w : X → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (hG : MemLp (fun x => w x * ∑' j, ‖g j x‖) 2) :
    Sobolev.TendstoLocalL2 ⊤ (fun N x => ∑ j ∈ Finset.range N, g j x) atTop
      (fun x => ∑' j, g j x) := by
  intro K _ hk
  let μ := volume.restrict K
  let G := fun x => ∑' j, ‖g j x‖
  let u := fun x => ∑' j, g j x
  let v := fun N x => ∑ j ∈ Finset.range N, g j x
  have hs' : ∀ᵐ x ∂μ, Summable (fun j => ‖g j x‖) := ae_restrict_of_ae hs
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (hw.inv₀ (fun x => (hp x).ne')).continuousOn
  have hmaj : MemLp G 2 μ := by
    refine (hG.restrict K).of_le_mul (c := B)
      (AEStronglyMeasurable.tsum (f := fun j x => ‖g j x‖) fun j => (hm j).norm.restrict) ?_
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    have he : G x = (w x)⁻¹ * (w x * G x) := (inv_mul_cancel_left₀ (hp x).ne' _).symm
    exact (congrArg norm he).le.trans ((norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)))
  have hu : AEStronglyMeasurable u μ := (AEStronglyMeasurable.tsum hm).restrict
  have hv (N) : AEStronglyMeasurable (v N) μ := by
    simpa only [← Finset.sum_apply, v, μ] using
      (Finset.aestronglyMeasurable_sum (Finset.range N) (fun j _ => hm j)).restrict (s := K)
  refine ⟨hmaj.of_le hu ?_, ?_⟩
  · filter_upwards [hs'] with x hx using (norm_tsum_le_tsum_norm hx).trans (le_abs_self _)
  let D := (2 : ℝ) • G
  have hd : MemLp D 2 μ := hmaj.const_smul _
  have hb (N) : ∀ᵐ x ∂μ, ‖(v N - u) x‖ ≤ ‖D x‖ := by
    filter_upwards [hs'] with x hx
    have hu' : ‖u x‖ ≤ G x := norm_tsum_le_tsum_norm hx
    have hv' : ‖v N x‖ ≤ G x := (norm_sum_le _ _).trans
      (hx.sum_le_tsum _ (fun _ _ => norm_nonneg _))
    exact (norm_sub_le _ _).trans ((add_le_add hv' hu').trans
      ((two_mul _).symm.le.trans (le_abs_self _)))
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => ‖(v n - u) x‖ₑ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) := by
    filter_upwards [hs'] with x hx
    have hz : Tendsto (fun n => (v n - u) x) atTop (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr hx.of_norm.tendsto_sum_tsum_nat
    simpa only [Function.comp_def, ENNReal.toReal_ofNat, ENNReal.rpow_two, enorm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (ENNReal.continuous_rpow_const (y := (2 : ℝ≥0∞).toReal)).continuousAt.tendsto.comp
        (continuous_enorm.continuousAt.tendsto.comp hz)
  have he := tendsto_lintegral_of_dominated_convergence' (μ := μ)
    (F := fun n x => ‖(v n - u) x‖ₑ ^ (2 : ℝ≥0∞).toReal) (f := fun _ => 0)
    (fun x => ‖D x‖ₑ ^ (2 : ℝ≥0∞).toReal) (fun n => ((hv n).sub hu).enorm.pow_const _)
    (fun n => (hb n).mono fun _ hx => ENNReal.rpow_le_rpow
      (enorm_le_iff_norm_le.mpr hx) ENNReal.toReal_nonneg)
    ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top).mp hd.2).ne ht
  rw [lintegral_zero] at he
  have hr := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).continuousAt.tendsto.comp he
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hr
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  exact hr

theorem shell_local {f : X → ℂ} (hf : MemLp (fun x => p x • f x) 2) {C : ℝ}
    (hC : 0 ≤ C) (e : ℕ) {g : ℕ → X → E} (hm : ∀ j, AEStronglyMeasurable (g j) volume)
    (h : ∀ i j, eLpNorm (fun x => gainWeight e x • g j x) 2 (volume.restrict (shell i)) ≤
      ENNReal.ofReal (C * shellWeight i j * pieceSize f j)) :
    (∀ᵐ x, Summable (fun j => ‖g j x‖)) ∧
      MemLp (fun x => gainWeight e x • ∑' j, g j x) 2 ∧
      eLpNorm (fun x => gainWeight e x • ∑' j, g j x) 2 volume ≤
        ENNReal.ofReal (C * rowBound) * eLpNorm (fun x => p x • f x) 2 volume ∧
      Sobolev.TendstoLocalL2 ⊤ (fun N x => ∑ j ∈ Finset.range N, g j x) atTop
        (fun x => ∑' j, g j x) := by
  have hw := (gainWeight_continuous e).aestronglyMeasurable (μ := volume)
  obtain ⟨hs, hG, hb⟩ := shell_series hf hC (g := fun j x => gainWeight e x • g j x)
    (fun j => hw.smul (hm j)) h
  simp only [norm_smul, Real.norm_of_nonneg (gainWeight_pos e _).le, tsum_mul_left] at hs hG hb
  have hu : ∀ᵐ x, Summable (fun j => ‖g j x‖) := by
    filter_upwards [hs] with x hx
    simpa only [← mul_assoc, inv_mul_cancel₀ (gainWeight_pos e x).ne', one_mul] using
      hx.mul_left (gainWeight e x)⁻¹
  have hd : ∀ᵐ x, ‖gainWeight e x • ∑' j, g j x‖ ≤ ‖gainWeight e x * ∑' j, ‖g j x‖‖ := by
    filter_upwards [hu] with x hx
    rw [norm_smul, Real.norm_of_nonneg (gainWeight_pos e x).le]
    exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hx)
      (gainWeight_pos e x).le).trans (le_abs_self _)
  exact ⟨hu, hG.of_le (hw.smul (AEStronglyMeasurable.tsum hm)) hd,
    (eLpNorm_mono_ae hd).trans hb,
    local_square_series hm hu (gainWeight_continuous e) (gainWeight_pos e) hG⟩

end Curvature.Extension.Radial
