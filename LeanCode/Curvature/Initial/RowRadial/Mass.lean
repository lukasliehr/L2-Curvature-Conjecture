import Curvature.Initial.RowRadial.Data

/-!
# Angular integral of the radial L² norm

The b-function is taken to be zero on the fixed exceptional
set. Its square integral is the original spectral norm squared.
Cauchy–Schwarz on the cap gives the factor √π times its radius.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowRadial
open Angular (Sphere Space σ)
open DiagonalCaps (Geometry Caps Side)
open StructuredSymbol (Pair)
open Inversion (Seed)
open CompactPair (Coefficient Admissible wave frequencies)
open Coarea.Polar (radial)
open Differentiate (unit normalization)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable {A : Caps} (D : Side A) (f : D.inputs)

theorem square {Y E : Type*} [MeasurableSpace Y] [ENorm E] (μ : Measure Y) (F : Y → E) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ y, ‖F y‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := F) (μ := μ) (p := 2) two_ne_zero

theorem b_energy : (∫⁻ w, ‖b D f w‖ₑ ^ 2 ∂σ) = ‖f.val‖ₑ ^ 2 := by
  have he := (data D f).energy_total
  rw [weighted_eq,← square,eLpNorm_congr_ae (D.rep_ae f),← Lp.enorm_def] at he
  refine Eq.trans (lintegral_congr_ae ?_) he
  filter_upwards [good D f] with w hw
  rw [← ofReal_norm,Real.norm_of_nonneg (b_nonneg D f w)]
  exact b_sq D f hw

theorem b_norm : eLpNorm (b D f) 2 σ = ‖f.val‖ₑ :=
  (ENNReal.pow_right_strictMono (by decide : (2:ℕ) ≠ 0)).injective
    ((square σ (b D f)).trans (b_energy D f))

theorem b_mem : MemLp (b D f) 2 σ :=
  ⟨(b_measurable D f).aestronglyMeasurable,(b_norm D f).trans_lt enorm_lt_top⟩

theorem b_integrable : IntegrableOn (b D f) D.cap σ :=
  ((b_mem D f).integrable (by norm_num)).integrableOn

theorem cap_area :
    (σ D.cap) ^ (1/2:ℝ) = ENNReal.ofReal (√π * A.c * A.scale) := by
  have h₀ : 0 ≤ A.c * A.scale := mul_nonneg (zero_le_one.trans A.radius) A.scale_pos.le
  have h₁ : A.c * A.scale ≤ 2 := A.small.trans (by norm_num)
  rw [Side.cap,Caps.cap,(CapArea.caps D.center h₀).2,min_eq_left h₁,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow,
    Real.sqrt_mul Real.pi_pos.le,Real.sqrt_sq h₀,mul_assoc]

theorem b_L1 :
    eLpNorm (b D f) 1 (σ.restrict D.cap) ≤ ENNReal.ofReal (√π * A.c * A.scale) * ‖f.val‖ₑ := by
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    ((b_mem D f).restrict D.cap).1
  rw [Measure.restrict_apply_univ,ENNReal.toReal_one,ENNReal.toReal_ofNat,
    show (1/1-1/2:ℝ) = 1/2 by norm_num,cap_area,mul_comm] at hh
  exact hh.trans (mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
    (b_norm D f)) _)

theorem b_integral :
    (∫ w in D.cap, b D f w ∂σ) ≤ √π * A.c * A.scale * ‖f.val‖ := by
  have hr := A.radius
  have hs := A.scale_pos
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)
    (b_L1 D f)
  rw [eLpNorm_one_eq_lintegral_enorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    toReal_enorm,← integral_norm_eq_lintegral_enorm (b_integrable D f).aestronglyMeasurable] at hh
  simpa only [Real.norm_of_nonneg (b_nonneg D f _)] using hh

def majorant (w : Sphere) := ∫ r, ‖RadialPlancherel.φ multiplier (D.rep f) w r‖ ∂radial

theorem majorant_nonneg (w : Sphere) : 0 ≤ majorant D f w :=
  integral_nonneg fun _ => norm_nonneg _

theorem majorant_measurable : Measurable (majorant D f) :=
  ((data D f).φ_measurable.norm.stronglyMeasurable.integral_prod_right' (ν := radial)).measurable

theorem majorant_integrable : Integrable (majorant D f) σ := by
  have hd := data D f
  refine ⟨(majorant_measurable D f).aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have he : (∫⁻ w, RadialPlancherel.mass multiplier (D.rep f) w ∂σ) < ⊤ := by
    rw [hd.mass_total]
    exact hasFiniteIntegral_iff_enorm.mp hd.first.2
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) he
  filter_upwards [hd.good] with w hw
  rw [← ofReal_norm,Real.norm_of_nonneg (majorant_nonneg D f w),majorant,
    integral_norm_eq_lintegral_enorm (hd.slice_measurable w).aestronglyMeasurable]
  exact ENNReal.ofReal_toReal_le

theorem ray_bound (u : Seed) (x : Space) (w : Sphere) :
    ‖ray D f u x w‖ ≤ majorant D f w :=
  RadialPlancherel.profile_bound _ _ _ _

end Curvature.Initial.RowRadial
