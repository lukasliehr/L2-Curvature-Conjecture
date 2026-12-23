import Curvature.Aggregation.TensorCoarea.Core

/-!
# Radial bounds at a variable level

Lemma `st:strichartz-energy-bridge:hessian-L4`, step 1 and the pointwise part of step 2. The radial
transform of a datum on the annulus `μ/2 ≤ |ξ| ≤ 2μ` is bounded at every level by the energy on its
ray, by the Cauchy--Schwarz inequality on an interval of length `3μ/2`. Two applications of the same
inequality on the sphere bound the fourth power of a synthesis by an angular square.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology
noncomputable section

namespace Curvature.Strichartz.Remainder

open Angular (Space Sphere σ)
open Aggregation.Spectral (F J Datum annulus synthesis square_polar F_le ray_annulus)
open Aggregation.TensorCoarea (Moment moment angularSquare lintegral_square_le)

variable {h : Space → ℂ} {μ : ℝ}

/-- The Cauchy--Schwarz inequality for squares of extended integrals. -/
theorem lintegral_mul_square {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f g : Y → ℝ≥0∞}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ y, f y * g y ∂ν)^2 ≤ (∫⁻ y, f y^2 ∂ν) * ∫⁻ y, g y^2 ∂ν := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg
  have h2 (x : ℝ≥0∞) : (x^(1/2:ℝ))^2 = x := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  refine (pow_le_pow_left' h1 2).trans_eq ?_
  rw [mul_pow,h2,h2]
  simp only [ENNReal.rpow_two]

/-- The energy `∫₀^∞ |h(λω)|² λ⁴ dλ` on a ray. -/
def rayEnergy (h : Space → ℂ) (ω : Sphere) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0:ℝ), (ENNReal.ofReal (r^2) * ‖h (r • (ω:Space))‖ₑ)^2

/-- The ray energies integrate to the square of `‖λh‖₂`. -/
theorem rayEnergy_total (hh : Measurable h) : ∫⁻ ω, rayEnergy h ω ∂σ = moment h^2 := by
  have hm : Measurable fun ξ : Space => ‖ξ‖ • h ξ := measurable_norm.smul hh
  refine (lintegral_congr fun ω => ?_).trans (square_polar hm).symm
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr₀ : (0:ℝ) ≤ r := le_of_lt hr
  have h₁ : ‖r • (ω:Space)‖ = r := by
    rw [norm_smul,norm_eq_of_mem_sphere ω,mul_one,Real.norm_of_nonneg hr₀]
  change (ENNReal.ofReal (r^2) * ‖h (r • (ω:Space))‖ₑ)^2 =
    ENNReal.ofReal (r^2) * ‖‖r • (ω:Space)‖ • h (r • (ω:Space))‖ₑ^2
  rw [h₁,enorm_smul,Real.enorm_of_nonneg hr₀,mul_pow,mul_pow,ENNReal.ofReal_pow hr₀,← mul_assoc,
    ← pow_two]

/-- The bound of the radial transform at any level. -/
theorem radial_square (hμ : 0 < μ) (d : Datum (annulus μ) h) (s : ℝ) (ω : Sphere) :
    ‖F h s ω‖ₑ^2 ≤ ENNReal.ofReal (3*μ/2) * rayEnergy h ω := by
  let f : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r^2) * ‖h (r • (ω:Space))‖ₑ
  have hf : Measurable f := (measurable_id.pow_const 2).ennreal_ofReal.mul
    (d.borel.comp (measurable_id.smul_const (ω:Space))).enorm
  have h₀ (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) (hn : r ∉ Icc (μ/2) (2*μ)) : f r = 0 := by
    have he : h (r • (ω:Space)) = 0 := d.off _ fun h' => hn ((ray_annulus hr ω).mp h')
    change ENNReal.ofReal (r^2) * ‖h (r • (ω:Space))‖ₑ = 0
    rw [he,enorm_zero,mul_zero]
  have h₁ : ∫⁻ r in Ioi (0:ℝ), f r ≤ ∫⁻ r in Icc (μ/2) (2*μ), f r :=
    calc ∫⁻ r in Ioi (0:ℝ), f r = ∫⁻ r in Ioi (0:ℝ), (Icc (μ/2) (2*μ)).indicator f r :=
          setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
            by_cases hn : r ∈ Icc (μ/2) (2*μ)
            · exact (indicator_of_mem hn f).symm
            · exact (h₀ r hr hn).trans (indicator_of_notMem hn f).symm
      _ ≤ ∫⁻ r, (Icc (μ/2) (2*μ)).indicator f r := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_indicator measurableSet_Icc f
  have h₂ : ‖F h s ω‖ₑ ≤ ∫⁻ r in Icc (μ/2) (2*μ), f r :=
    (F_le h s ω).trans ((indicator_le_self _ _ ω).trans h₁)
  refine (pow_le_pow_left' h₂ 2).trans ((lintegral_square_le hf.aemeasurable).trans ?_)
  rw [Measure.restrict_apply_univ,Real.volume_Icc,show 2*μ - μ/2 = 3*μ/2 by ring]
  exact mul_le_mul_right (lintegral_mono_set fun r hr => (half_pos hμ).trans_le hr.1) _

/-- The squares of the transforms at levels depending on the angle. -/
theorem level_square (hμ : 0 < μ) (d : Datum (annulus μ) h) (φ : Sphere → ℝ) :
    ∫⁻ ω, ‖F h (φ ω) ω‖ₑ^2 ∂σ ≤ ENNReal.ofReal (3*μ/2) * moment h^2 := by
  refine (lintegral_mono fun ω => radial_square hμ d (φ ω) ω).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,rayEnergy_total d.borel]

/-- A datum on an annulus has the moments needed for the synthesis on the whole sphere. -/
theorem annulus_moment (hμ : 0 < μ) (d : Datum (annulus μ) h) : Moment univ h :=
  .of_annulus hμ d fun _ _ hn => absurd (mem_univ _) hn

section Point

variable {φ : Sphere → ℝ} (hφ : Continuous φ) {a : Sphere → ℂ} (ha : Continuous a)
include hφ ha

/-- The square of a synthesis at one point. -/
theorem synthesis_square (d : Moment univ h) : ‖synthesis φ a h‖ₑ^2 ≤
    ENNReal.ofReal (4*π) * ∫⁻ ω in univ, ‖a ω‖ₑ^2 * ‖F h (φ ω) ω‖ₑ^2 ∂σ := by
  obtain ⟨C,hC⟩ := (isCompact_univ (X := Sphere)).exists_bound_of_continuousOn ha.continuousOn
  have h₁ := d.point_square hφ.measurable (ha.stronglyMeasurable.indicator .univ) ⟨C,hC⟩ .univ
  rwa [Angular.sphere_mass_ennreal] at h₁

/-- The fourth power of a synthesis at one point. -/
theorem synthesis_fourth (hμ : 0 < μ) (d : Datum (annulus μ) h) : ‖synthesis φ a h‖ₑ^4 ≤
    ENNReal.ofReal (4*π)^2 * (ENNReal.ofReal (3*μ/2) * moment h^2) *
      ∫⁻ ω in univ, (‖a ω‖ₑ^2)^2 * ‖F h (φ ω) ω‖ₑ^2 ∂σ := by
  have m := annulus_moment hμ d
  have hF : Measurable fun ω => ‖F h (φ ω) ω‖ₑ :=
    (Measurable.comp (g := fun z : ℝ × Sphere => F h z.1 z.2) (f := fun ω => (φ ω,ω)) m.F_borel
      (hφ.measurable.prodMk measurable_id)).enorm
  have h₁ := pow_le_pow_left' (synthesis_square hφ ha m) 2
  rw [← pow_mul,mul_pow] at h₁
  refine h₁.trans ?_
  rw [Measure.restrict_univ,mul_assoc]
  refine mul_le_mul_right ?_ _
  have h₂ := lintegral_mul_square (ν := σ) (f := fun ω => ‖a ω‖ₑ^2 * ‖F h (φ ω) ω‖ₑ)
    (g := fun ω => ‖F h (φ ω) ω‖ₑ) (((ha.measurable.enorm.pow_const 2).mul hF).aemeasurable)
    hF.aemeasurable
  refine Eq.trans_le ?_ (h₂.trans ((mul_le_mul_right (level_square hμ d φ) _).trans_eq ?_))
  · exact congrArg (·^2) (lintegral_congr fun ω => by rw [mul_assoc,← pow_two])
  · rw [mul_comm]
    exact congrArg _ (lintegral_congr fun ω => mul_pow _ _ _)

end Point

/-- A fourth root of an inequality of extended numbers. -/
theorem le_of_fourth {a c : ℝ≥0∞} (hac : a^4 ≤ c^4) : a ≤ c := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_natCast] at hac
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).mp hac

/-- A square root of an inequality of extended numbers. -/
theorem le_of_square {a c : ℝ≥0∞} (hac : a^2 ≤ c^2) : a ≤ c := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_natCast] at hac
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).mp hac

theorem norm_fourth {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] (f : Y → E)
    (ν : Measure Y) : eLpNorm f 4 ν^4 = ∫⁻ y, ‖f y‖ₑ^4 ∂ν := by
  have h₁ := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := ν) (p := 4) (by norm_num)
  have h₂ (x : ℝ≥0∞) : x^((4:ℝ≥0):ℝ) = x^4 := by
    rw [← ENNReal.rpow_natCast]
    norm_num
  have h₃ : ((4:ℝ≥0):ℝ≥0∞) = 4 := by norm_num
  rw [h₃] at h₁
  simpa only [h₂] using h₁

theorem norm_square {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E] (f : Y → E)
    (ν : Measure Y) : eLpNorm f 2 ν^2 = ∫⁻ y, ‖f y‖ₑ^2 ∂ν := by
  have h₁ := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := ν) (p := 2) (by norm_num)
  have h₂ (x : ℝ≥0∞) : x^((2:ℝ≥0):ℝ) = x^2 := by
    rw [← ENNReal.rpow_natCast]
    norm_num
  have h₃ : ((2:ℝ≥0):ℝ≥0∞) = 2 := by norm_num
  rw [h₃] at h₁
  simpa only [h₂] using h₁

end Curvature.Strichartz.Remainder
