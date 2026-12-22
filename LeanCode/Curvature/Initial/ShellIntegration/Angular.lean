import Curvature.Initial.ShellIntegration.Transverse
import Curvature.Initial.ShellIntegration.Freezing

/-!
# The angular difference in the high-shell pairing

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). Cauchy–
Schwarz on the product of Cartesian space and the sphere combines
the angular L² difference with the integrated transverse estimate.
All preliminary bounds use nonnegative integrals, including on
exceptional directions of the radial transform.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


open ScalarAssembly (normalization_pos)
open ScalarAssembly.LeafAmplitude (term)
open Sobolev (classicalGradient)

private theorem cauchy {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℂ}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ y, ‖f y‖ₑ * ‖g y‖ₑ ∂μ)^2 ≤
      (∫⁻ y, ‖f y‖ₑ^2 ∂μ) * (∫⁻ y, ‖g y‖ₑ^2 ∂μ) := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.enorm.aemeasurable hg.enorm.aemeasurable
  simp only [ENNReal.rpow_two] at hh
  refine (ENNReal.pow_le_pow_left (n := 2) hh).trans_eq ?_
  rw [mul_pow,← ENNReal.rpow_mul_natCast,← ENNReal.rpow_mul_natCast,
    show (1/2:ℝ) * ↑(2:ℕ) = 1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_one]

private theorem section_square {d : Amplitude} (hd : Measurable d) {L : ℝ}
    (hl : ∀ w, eLpNorm (fun x => d (x,w)) 2 volume ≤ ENNReal.ofReal L) :
    (∫⁻ z, ‖d z‖ₑ ^ 2 ∂(volume.prod Angular.σ)) ≤ ENNReal.ofReal (4*π) * ENNReal.ofReal L ^ 2 := by
  rw [lintegral_prod_symm _ (hd.enorm.pow_const (2:ℕ)).aemeasurable]
  calc
    _ ≤ ∫⁻ _ : Sphere, ENNReal.ofReal L ^ 2 ∂Angular.σ := by
      refine lintegral_mono fun w => ?_
      exact (RadialPlancherel.square (fun x => d (x,w)) volume).symm.trans_le
        (ENNReal.pow_le_pow_left (hl w))
    _ = _ := by rw [lintegral_const,Angular.sphere_mass_ennreal,mul_comm]

theorem angular_product {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {d : Amplitude} (hd : Bounded d) (f : D) {v : Space → ℂ} (hv : Measurable v) :
    ‖pair (a.T σ hd f) v‖ₑ ≤ ENNReal.ofReal normalization *
      ∫⁻ z, ‖d z‖ₑ * ‖tested u σ f v z‖ₑ ∂(volume.prod Angular.σ) := by
  have hm : Measurable (fun z => ‖d z‖ₑ * ‖tested u σ f v z‖ₑ) :=
    hd.measurable.enorm.mul (tested_measurable a σ f hv).enorm
  rw [pair,lintegral_prod _ hm.aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
  dsimp only
  rw [ScalarAssembly.LeafAmplitude.operator a σ hd MeasurableSet.univ (all_angles f),
    setIntegral_univ]
  refine le_trans (b := ‖v x‖ₑ * ‖normalization •
    ∫ w, term u σ d f univ (x,w) ∂Angular.σ‖ₑ) ?_ ?_
  · rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm ..)
  rw [enorm_smul,Real.enorm_of_nonneg normalization_pos.le,mul_left_comm]
  refine mul_le_mul_right ((mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _).trans_eq ?_) _
  rw [← lintegral_const_mul' _ _ enorm_ne_top]
  apply lintegral_congr
  intro w
  simp only [term,tested,profileAt,smul_eq_mul,enorm_mul]
  ring

def angularCost (A C : ℝ) := normalization * √(4*π) * (A * C) * 2 * √(2*π)

theorem angularCost_nonneg {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) :
    0 ≤ angularCost A C := by
  have hn := normalization_pos
  unfold angularCost
  positivity

namespace Data
variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Amplitude} {A V Λ : ℝ} {h : Width} {C : ℝ} (H : Data a σ b A V Λ)

variable {v : Space → ℂ} (hv : ContDiff ℝ 1 v) (hm : MemLp v 2 volume)
    (hd : MemLp (classicalGradient v) 2 volume)
include H hv hm hd

theorem angular_bound (hC : 0 ≤ C) (Q : Fine C h) (f : D) :
    ‖pair (a.T σ (remainder_bounded Q H.div_bound) f) v‖ ≤
      angularCost A C * V * ‖(timesRadius f).val‖ *
        (h.val * √(lpNorm v 2 volume) * √(lpNorm (classicalGradient v) 2 volume)) := by
  have ha := H.A_pos
  have hp := H.pos
  have hw := h.property.1
  have hn := angularCost_nonneg ha.le hC
  have hb := remainder_bounded Q H.div_bound
  have hs := section_square hb.measurable
    (remainder_difference Q H.div_bound (mul_nonneg ha.le hp.le) H.difference)
  have hc := (cauchy (μ := volume.prod Angular.σ) hb.measurable
    (tested_measurable a σ f hv.continuous.measurable)).trans
      (mul_le_mul' hs (H.tested_square hv hm hd f))
  have he := ENNReal.pow_le_pow_left (n := 2)
    (angular_product a σ hb f hv.continuous.measurable)
  rw [mul_pow] at he
  have hle := he.trans (mul_le_mul_right hc _)
  have hfin : extended v ≠ ⊤ := hm.2.ne
  have hfin' : extended (classicalGradient v) ≠ ⊤ := hd.2.ne
  have ht := ENNReal.toReal_mono (by finiteness) hle
  simp only [extended,ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    normalization_pos.le,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*π),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*π),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ A * V * C * h.val),
    ENNReal.toReal_ofNat,toReal_eLpNorm hm.1,toReal_eLpNorm hd.1,toReal_enorm] at ht
  apply le_of_sq_le_sq _ (by positivity)
  refine ht.trans_eq ?_
  unfold angularCost
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 4*π),Real.sq_sqrt (by positivity : 0 ≤ 2*π),
    Real.sq_sqrt (lpNorm_nonneg (f := v)),Real.sq_sqrt (lpNorm_nonneg (f := classicalGradient v))]
  ring

end Data
end Curvature.Initial.ShellIntegration
