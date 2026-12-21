import Curvature.Sharp.Interpolation.Complex
import Curvature.Sharp.Interpolation.Dilation
import Curvature.Sharp.Setting.Basic

/-!
# Tonelli and the exact extended Sobolev norm

Apply Tonelli to the norm of the whole frequency array.
No integrability of its fractional derivative is assumed in
`sc:sharp:interpolation` (a).
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Interpolation
open Sobolev (L2Class Domain Hs weight weight_pos continuous_weight)
open Curvature.Interpolation (Pair inclusion c c_pos)

variable {r s : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E]

variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem complex_K_extended (hr : 0 < r) (f : L2Class 2 E) :
    ENNReal.ofReal ((complexPair E).K r f) ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (fraction r (weight ξ)) * ‖(𝓕 f : L2Class 2 E) ξ‖ₑ ^ 2 := by
  rw [← ENNReal.ofReal_pow ((complexPair E).K_nonneg _ (complex_total f)),complex_K hr,
    ofReal_integral_eq_lintegral_ofReal (density_integrable _ _) (Eventually.of_forall
      fun _ => mul_nonneg (fraction_nonneg _ _) (sq_nonneg _))]
  apply lintegral_congr
  intro ξ
  rw [density,ENNReal.ofReal_mul (fraction_nonneg _ _),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem measurable_joint (s : ℝ) (g : L2Class 2 E) :
    Measurable (fun z : ℝ × X => scalar s z.1 (weight z.2) * ‖g z.2‖ₑ^2) := by
  have hw : Measurable (fun z : ℝ × X => weight z.2) :=
    continuous_weight.measurable.comp measurable_snd
  have h : Measurable (fun z : ℝ × X => ‖g z.2‖ₑ) :=
    (Lp.stronglyMeasurable g).enorm.comp measurable_snd
  have hn : Measurable (fun z : ℝ × X => z.1 ^ 2 * weight z.2 ^ 2) :=
    (measurable_fst.pow_const (2:ℕ)).mul (hw.pow_const (2:ℕ))
  have hf : Measurable (fun z : ℝ × X => fraction z.1 (weight z.2)) :=
    hn.div (measurable_const.add hn)
  have ht : Measurable (fun z : ℝ × X => z.1 ^ (-s)) :=
    measurable_fst.pow_const (-s)
  exact ((measurable_fst.inv.ennreal_ofReal.mul (ht.ennreal_ofReal.pow_const (2:ℕ))).mul
    hf.ennreal_ofReal).mul (h.pow_const (2:ℕ))

omit [CompleteSpace E] in
theorem size_frequency_sq (s : ℝ) (g : L2Class 2 E) :
    hSize s g ^ 2 = ∫⁻ ξ, ENNReal.ofReal (weight ξ ^ (2*s)) * ‖g ξ‖ₑ ^ 2 := by
  have hh : hSize s g ^ 2 = ∫⁻ ξ, ‖weight ξ ^ s • g ξ‖ₑ^2 := by
    simpa [hSize] using eLpNorm_nnreal_pow_eq_lintegral
      (f := fun ξ => weight ξ ^ s • g ξ) (μ := volume) (p := 2) two_ne_zero
  rw [hh]
  apply lintegral_congr
  intro ξ
  rw [enorm_smul,mul_pow,Real.enorm_of_nonneg (Real.rpow_nonneg (weight_pos _).le _),
    ← ENNReal.ofReal_pow (Real.rpow_nonneg (weight_pos _).le _),sq (weight ξ ^ s),
    ← Real.rpow_add (weight_pos ξ),two_mul]

theorem complex_size_sq (hs : s ∈ Ioo (0:ℝ) 1) (f : L2Class 2 E) :
    (complexPair E).size s f ^ 2 =
      ENNReal.ofReal (c s) * hSize s (𝓕 f : L2Class 2 E) ^ 2 := by
  let g : L2Class 2 E := 𝓕 f
  let W := fun r ξ => scalar s r (weight ξ) * ‖g ξ‖ₑ^2
  rw [Pair.size_sq _ _ (complex_total f)]
  calc
    _ = ∫⁻ r in Ioi (0:ℝ), ∫⁻ ξ, W r ξ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [Pair.weighted,mul_pow,complex_K_extended hr,← mul_assoc,
        ← lintegral_const_mul' _ _ (by finiteness)]
      apply lintegral_congr
      intro ξ
      unfold W scalar
      simp only [mul_assoc,g]
    _ = ∫⁻ ξ, ∫⁻ r in Ioi (0:ℝ), W r ξ :=
      lintegral_lintegral_swap (f := W) (measurable_joint s g).aemeasurable
    _ = _ := by
      rw [size_frequency_sq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro ξ
      unfold W
      rw [lintegral_mul_const' _ _ (by finiteness),scalar_integral hs (weight_pos _),
        mul_comm _ (ENNReal.ofReal (c s)),mul_assoc]

theorem complex_size (hs : s ∈ Ioo (0:ℝ) 1) (f : L2Class 2 E) :
    (complexPair E).size s f = ENNReal.ofReal (√(c s)) * hSize s (𝓕 f : L2Class 2 E) := by
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).injective
  dsimp only
  rw [ENNReal.rpow_two,ENNReal.rpow_two,complex_size_sq hs,mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (c_pos hs).le]

end Curvature.Sharp.Interpolation
