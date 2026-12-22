import Curvature.Initial.LeafAmplitude.Radial

/-!
# Angular integration of the leaf bound

Apply Cauchy–Schwarz in the extended norm, then Tonelli to the
joint Borel field. The area factor is the measure of the actual
set of directions, including when that measure is zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field)
open RadialPlancherel (profile)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {d : Space × Sphere → ℂ} {E : Set Sphere} {h : D} {R : ℝ}

namespace LeafAmplitude
open Differentiate (normalization)
open ScalarSigns (timesRadius)

theorem angular {v : Sphere → ℂ} (hv : Measurable v) (E : Set Sphere) :
    ‖∫ w in E, v w ∂Angular.σ‖ₑ ^ 2 ≤ Angular.σ E * ∫⁻ w in E, ‖v w‖ₑ^2 ∂Angular.σ := by
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (hv.aestronglyMeasurable (μ := Angular.σ.restrict E))
  rw [eLpNorm_one_eq_lintegral_enorm,Measure.restrict_apply_univ,ENNReal.toReal_one,
      ENNReal.toReal_ofNat,show (1/1-1/2:ℝ) = 1/2 by norm_num] at hh
  refine (pow_le_pow_left₀ (by simp) ((enorm_integral_le_lintegral_enorm v).trans hh) 2).trans_eq ?_
  rw [mul_pow,square,← ENNReal.rpow_mul_natCast,show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num,
    ENNReal.rpow_one,mul_comm]

theorem integrate (hd : Bounded d) (hE : MeasurableSet E) (hs : AngleSupport h E) :
    extended (a.T σ hd h) ^ 2 ≤
      ENNReal.ofReal (normalization ^ 2) * Angular.σ E *
        ∫⁻ w in E, ∫⁻ x, ‖term u σ d h E (x,w)‖ₑ ^ 2 ∂volume ∂Angular.σ := by
  have hm := term_measurable a σ hd hE hs
  rw [extended,square,← lintegral_lintegral_swap (f := fun x w => ‖term u σ d h E (x,w)‖ₑ^2)
      (hm.enorm.pow_const (2:ℕ)).aemeasurable,← lintegral_const_mul'
      _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine lintegral_mono fun x => ?_
  rw [operator a σ hd hE hs,enorm_smul,mul_pow,← ofReal_norm,
    Real.norm_of_nonneg normalization_pos.le,← ENNReal.ofReal_pow normalization_pos.le,mul_assoc]
  exact mul_le_mul_right (angular (hm.comp (measurable_const.prodMk measurable_id)) E) _

end LeafAmplitude

namespace Phase
open Differentiate (normalization)
open LeafAmplitude (integrate mass data term)
open ScalarSigns (timesRadius)

theorem leaf_amplitude_extended (hd : Bounded d) (hE : MeasurableSet E) (hs : AngleSupport h E) :
    extended (a.T σ hd h)^2 ≤ ENNReal.ofReal (2*π) * Angular.σ E *
      ENNReal.ofReal (normalization^2) * a.densitySup σ * (a.leafSup σ d E)^2 *
      ‖(timesRadius h).val‖ₑ^2 := by
  have ht :
      (∫⁻ w in E, ∫⁻ x, ‖term u σ d h E (x,w)‖ₑ ^ 2 ∂volume ∂Angular.σ) ≤
        a.densitySup σ * (a.leafSup σ d E)^2 *
          ∫⁻ w, ∫⁻ s, ‖profile 1 (LeafAmplitude.input h E) w s‖ₑ ^ 2 ∂volume ∂Angular.σ := by
    rw [← lintegral_const_mul _ (data hE hs).square_measurable]
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := E)) (fun _ => le_rfl))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := Angular.σ) hE] with w hw
    simp only [term]
    exact a.leaf_section σ hd (w := w) (E := E) hw (F := profile 1 (LeafAmplitude.input h E) w)
      ((data hE hs).continuous w).measurable
  rw [mass hE hs] at ht
  refine (integrate a σ hd hE hs).trans ((mul_le_mul_right ht _).trans_eq ?_)
  ac_rfl

end Phase
end Curvature.Initial.ScalarAssembly
