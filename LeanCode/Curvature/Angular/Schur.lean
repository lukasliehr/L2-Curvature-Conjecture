import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bilinear Schur bound on a product

Lemma 80.6, `st:xb-115:schur` (part12.tex, lines 577–625).
All row and column estimates are on nonnegative integrals. We first prove the
extended bound, then use finiteness of both L² norms to pass to real integrals.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Curvature

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {ν : Measure W} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f : Z → E} {g : W → F}

omit [IsFiniteMeasure μ] in
/-- Tonelli with the weight depending only on the first coordinate.
The column estimate follows by swapping coordinates. -/
private theorem lintegral_schur_row {H : Z × W → ℝ≥0∞} (hH : Measurable H)
    {M : ℝ≥0∞} (hrow : ∀ᵐ z ∂μ, ∫⁻ w, H (z, w) ∂ν ≤ M)
    {u : Z → ℝ≥0∞} (hu : AEMeasurable u μ) :
    (∫⁻ t, H t * u t.1 ∂μ.prod ν) ≤ M * ∫⁻ z, u z ∂μ := by
  rw [lintegral_prod (fun t => H t * u t.1) (hH.aemeasurable.mul hu.comp_fst),
    ← lintegral_const_mul'' M hu]
  refine lintegral_mono_ae ?_
  filter_upwards [hrow] with z hz
  rw [lintegral_mul_const (f := fun w => H (z, w)) _ (hH.comp measurable_prodMk_left)]
  exact mul_le_mul_left hz _

/-- The factorization used for Cauchy–Schwarz, valid also for zero mass. -/
private theorem schur_sqrt_mul (a b c : ℝ≥0∞) :
    (a * b ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ * (a * c ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ = a * b * c := by
  have hp : 0 ≤ (2 : ℝ)⁻¹ := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.mul_rpow_of_nonneg _ _ hp,
    ENNReal.rpow_rpow_inv two_ne_zero, ENNReal.rpow_rpow_inv two_ne_zero,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ hp hp,
    show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, ENNReal.rpow_one, mul_assoc]

private theorem eLpNorm_two_pow (u : Z → E) (ρ : Measure Z) :
    eLpNorm u 2 ρ ^ (2 : ℝ) = ∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ) ∂ρ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := ρ) (p := 2) two_ne_zero

/-- Extended version of `st:xb-115:schur`. Apply Cauchy–Schwarz to the
square roots of the weighted squares, preserving the a.e. hypotheses. -/
theorem lintegral_schur {H : Z × W → ℝ≥0∞} (hH : Measurable H)
    {M : ℝ≥0∞} (hrow : ∀ᵐ z ∂μ, ∫⁻ w, H (z, w) ∂ν ≤ M)
    (hcol : ∀ᵐ w ∂ν, ∫⁻ z, H (z, w) ∂μ ≤ M)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν) :
    (∫⁻ t, H t * ‖f t.1‖ₑ * ‖g t.2‖ₑ ∂μ.prod ν) ≤ M * eLpNorm f 2 μ * eLpNorm g 2 ν := by
  let P : Z × W → ℝ≥0∞ := fun t => H t * ‖f t.1‖ₑ ^ (2 : ℝ)
  let Q : Z × W → ℝ≥0∞ := fun t => H t * ‖g t.2‖ₑ ^ (2 : ℝ)
  have hP : AEMeasurable P (μ.prod ν) := hH.aemeasurable.mul (hf.enorm.pow_const _).comp_fst
  have hQ : AEMeasurable Q (μ.prod ν) := hH.aemeasurable.mul (hg.enorm.pow_const _).comp_snd
  have hP' : (∫⁻ t, P t ∂μ.prod ν) ≤ M * eLpNorm f 2 μ ^ (2 : ℝ) := by
    rw [eLpNorm_two_pow]
    exact lintegral_schur_row hH hrow (hf.enorm.pow_const (2 : ℝ))
  have hQ' : (∫⁻ t, Q t ∂μ.prod ν) ≤ M * eLpNorm g 2 ν ^ (2 : ℝ) := by
    rw [← lintegral_prod_swap, eLpNorm_two_pow]
    exact lintegral_schur_row (hH.comp measurable_swap) hcol (hg.enorm.pow_const (2 : ℝ))
  have hp : 0 ≤ (2 : ℝ)⁻¹ := by positivity
  have h := (ENNReal.lintegral_mul_norm_pow_le hP hQ hp hp (by norm_num)).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hP' hp) (ENNReal.rpow_le_rpow hQ' hp))
  simpa only [P, Q, schur_sqrt_mul] using h

variable {H : Z × W → ℝ} {M : ℝ}

/-- The scalar conclusion of `st:xb-115:schur` for lengths of L² functions.
`MemLp` allows any finite-valued a.e. strongly measurable representatives. -/
theorem integral_schur (hH : Measurable H) (hH₀ : ∀ t, 0 ≤ H t) (hM : 0 ≤ M)
    (hrow : ∀ᵐ z ∂μ, ∫⁻ w, ENNReal.ofReal (H (z, w)) ∂ν ≤ ENNReal.ofReal M)
    (hcol : ∀ᵐ w ∂ν, ∫⁻ z, ENNReal.ofReal (H (z, w)) ∂μ ≤ ENNReal.ofReal M)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    Integrable (fun t => H t * ‖f t.1‖ * ‖g t.2‖) (μ.prod ν) ∧
    (∫ t, H t * ‖f t.1‖ * ‖g t.2‖ ∂μ.prod ν) ≤ M * lpNorm f 2 μ * lpNorm g 2 ν := by
  have hm : AEStronglyMeasurable (fun t => H t * ‖f t.1‖ * ‖g t.2‖) (μ.prod ν) :=
    (hH.aestronglyMeasurable.mul hf.1.comp_fst.norm).mul hg.1.comp_snd.norm
  have h₀ : 0 ≤ᵐ[μ.prod ν] fun t => H t * ‖f t.1‖ * ‖g t.2‖ :=
    .of_forall fun t => mul_nonneg (mul_nonneg (hH₀ t) (norm_nonneg _)) (norm_nonneg _)
  have h : (∫⁻ t, ENNReal.ofReal (H t * ‖f t.1‖ * ‖g t.2‖) ∂μ.prod ν) ≤
      ENNReal.ofReal (M * lpNorm f 2 μ * lpNorm g 2 ν) := by
    simp only [ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_mul' lpNorm_nonneg, ofReal_lpNorm hf, ofReal_lpNorm hg]
    exact lintegral_schur hH.ennreal_ofReal hrow hcol hf.1 hg.1
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h₀).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hm]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hM lpNorm_nonneg) lpNorm_nonneg) h

/-- Operator-kernel conclusion of `st:xb-115:schur`, over either the real or
complex field. Measurability of the pairing follows from Borel measurability
of the kernel in the finite-dimensional operator space. -/
theorem integral_schur_inner {𝕜 : Type*} [RCLike 𝕜]
    [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (hH : Measurable H) (hH₀ : ∀ t, 0 ≤ H t) (hM : 0 ≤ M)
    (hrow : ∀ᵐ z ∂μ, ∫⁻ w, ENNReal.ofReal (H (z, w)) ∂ν ≤ ENNReal.ofReal M)
    (hcol : ∀ᵐ w ∂ν, ∫⁻ z, ENNReal.ofReal (H (z, w)) ∂μ ≤ ENNReal.ofReal M)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν)
    {K : Z × W → F →L[𝕜] E} (hK : Measurable[_, borel (F →L[𝕜] E)] K)
    (hKH : ∀ᵐ t ∂μ.prod ν, ‖K t‖ ≤ H t) :
    Integrable (fun t => ‖⟪f t.1, K t (g t.2)⟫_𝕜‖) (μ.prod ν) ∧
    (∫ t, ‖⟪f t.1, K t (g t.2)⟫_𝕜‖ ∂μ.prod ν) ≤ M * lpNorm f 2 μ * lpNorm g 2 ν := by
  obtain ⟨hI, hbound⟩ := integral_schur hH hH₀ hM hrow hcol hf hg
  haveI := FiniteDimensional.proper_rclike 𝕜 (F →L[𝕜] E)
  borelize (F →L[𝕜] E)
  have heval : Continuous (fun p : (F →L[𝕜] E) × F => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hKg : AEStronglyMeasurable (fun t => K t (g t.2)) (μ.prod ν) :=
    heval.comp_aestronglyMeasurable (hK.aestronglyMeasurable.prodMk hg.1.comp_snd)
  have hle : ∀ᵐ t ∂μ.prod ν, ‖⟪f t.1, K t (g t.2)⟫_𝕜‖ ≤ H t * ‖f t.1‖ * ‖g t.2‖ := by
    filter_upwards [hKH] with t ht
    calc
      _ ≤ ‖f t.1‖ * ‖K t (g t.2)‖ := norm_inner_le_norm _ _
      _ ≤ ‖f t.1‖ * (H t * ‖g t.2‖) :=
        mul_le_mul_of_nonneg_left ((K t).le_of_opNorm_le ht _) (norm_nonneg _)
      _ = _ := by rw [← mul_assoc, mul_comm ‖f t.1‖]
  have hi := (hI.mono' (hf.1.comp_fst.inner (𝕜 := 𝕜) hKg) hle).norm
  exact ⟨hi, (integral_mono_ae hi hI hle).trans hbound⟩

end Curvature
