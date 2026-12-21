import Curvature.Optical.Lapse.Trace.Slicing

/-!
# Hölder's inequality and the full comparison constant

For `st:first-optical:connection-lapse:trace`, the section
comparison costs K, the derivative comparison costs √K, and the
volume comparison costs K^(3/2). No finiteness of the ambient
volume or of a section is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Optical.Lapse

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {Φ : ℝ × Y → X} {σ : ℝ → Measure X}
    {f D : X → ℝ} {K m q p : ℝ}

theorem product_bound (hp : Real.HolderConjugate p q) (hm : 2 ≤ m)
    (hf : Measurable f) (hD : AEMeasurable D μ) :
    (∫⁻ x, ‖(‖f x‖^(m-1)) • D x‖ₑ ∂μ) ≤
      eLpNorm f (ENNReal.ofReal ((m-1)*q)) μ ^ (m-1) *
        eLpNorm D (ENNReal.ofReal p) μ := by
  letI : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
    hp.symm.ennrealOfReal
  have H := eLpNorm_smul_le_mul_eLpNorm (μ := μ) (p := ENNReal.ofReal q)
    (q := ENNReal.ofReal p) (r := 1) hD.aestronglyMeasurable
    (hf.norm.pow_const (m-1)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_norm_rpow f (by linarith : 0 < m-1),
    mul_comm (ENNReal.ofReal q),← ENNReal.ofReal_mul (by linarith : 0 ≤ m-1)] at H
  exact H

theorem transverse (hΦ : Measurable Φ) (hK : 1 ≤ K)
    (hv : (volume.prod ν).map Φ ≤ ENNReal.ofReal (K^(3/2:ℝ)) • μ)
    (hs : ∀ t, σ t ≤ ENNReal.ofReal K • ν.map (fun y => Φ (t,y)))
    (hp : Real.HolderConjugate p q) (hm : 2 ≤ m)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : eLpNorm f (ENNReal.ofReal ((m-1)*q)) μ < ⊤)
    (hD : AEMeasurable D μ)
    (hd : ∀ y, ∃ d : ℝ → ℝ, Continuous d ∧
      ∀ t, HasDerivAt (fun s => f (Φ (s,y))^2) (d t) t ∧
        |d t| ≤ 2 * √K * f (Φ (t,y)) * ‖D (Φ (t,y))‖)
    (v : ℝ) :
    (∫⁻ x, ‖f x‖ₑ ^ m ∂σ v) ≤
      ENNReal.ofReal m * ENNReal.ofReal K ^ 3 *
        eLpNorm f (ENNReal.ofReal ((m-1)*q)) μ ^ (m-1) * eLpNorm D (ENNReal.ofReal p) μ := by
  have hm' : 0 < m := by linarith
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hq := mul_pos (show 0 < m-1 by linarith) hp.symm.pos
  have h := transverse_bound hΦ hv hs hq hm (Real.sqrt_nonneg K) hf hn hi hD hd v
  refine h.trans ((mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
    (product_bound (μ := μ) hp hm hf hD) _) _) _).trans_eq ?_)
  have he : ENNReal.ofReal (m*√K) * ENNReal.ofReal (K^(3/2:ℝ)) =
      ENNReal.ofReal m * ENNReal.ofReal K ^ 2 := by
    rw [← ENNReal.ofReal_mul (by positivity),Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add hK',
      show (1/2:ℝ)+3/2 = 2 by norm_num,Real.rpow_two,ENNReal.ofReal_mul hm'.le,
      ENNReal.ofReal_pow hK'.le]
  rw [← mul_assoc (ENNReal.ofReal (m*√K)),he]
  ring

end Curvature.Optical.Lapse
