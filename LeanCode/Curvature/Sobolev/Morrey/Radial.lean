import Curvature.Extension.Ball.Density.Polar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Radial integrals for Morrey's estimate

The integrals use Borel volume, with the polar measure centered at the
point of evaluation. All powers below are real powers.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Real Topology

namespace Curvature.Sobolev.Morrey

variable {d : ℕ} {R p q : ℝ}

/-- Volume of the unit ball. -/
def unitVolume (d : ℕ) := volume.real (ball (0 : Domain d) 1)

theorem unitVolume_pos (d : ℕ) : 0 < unitVolume d :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

theorem ofReal_unitVolume (d : ℕ) :
    ENNReal.ofReal (unitVolume d) = volume (ball (0 : Domain d) 1) :=
  ENNReal.ofReal_toReal measure_ball_lt_top.ne

def exponent (d : ℕ) (p : ℝ) := 1 - d / p

def power (d : ℕ) (q : ℝ) := d - ((d : ℝ) - 1) * q

def constant (d : ℕ) (p : ℝ) :=
  ((d : ℝ) * unitVolume d)⁻¹ *
    (d * unitVolume d / power d p.conjExponent) ^ (1 / p.conjExponent)

def radial (c y : Domain d) := ‖y-c‖ ^ (1 - (d : ℝ))

theorem radial_nonneg (c y : Domain d) : 0 ≤ radial c y :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem radial_measurable (c : Domain d) : Measurable (radial c) := by
  unfold radial
  fun_prop

theorem integral_radius (hR : 0 < R) {b : ℝ} (hb : 0 < b) :
    (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (b-1))) = ENNReal.ofReal (R ^ b / b) := by
  have hi : IntegrableOn (fun r : ℝ ↦ r ^ (b-1)) (Ioo 0 R) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
  have he : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)] (fun r ↦ r ^ (b-1)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ h ↦ Real.rpow_nonneg h.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi he, restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith : -1 < b-1)),
    sub_add_cancel, Real.zero_rpow hb.ne', sub_zero]

local notation "S" => Metric.sphere (0 : Domain d) 1
local notation "σ" => Measure.toSphere (volume : Measure (Domain d))

variable [NeZero d]

theorem ball_volume (c : Domain d) (hR : 0 < R) :
    volume (ball c R) = ENNReal.ofReal (unitVolume d * R ^ d) := by
  rw [Measure.addHaar_ball volume c hR.le, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (unitVolume_pos _).le, ofReal_unitVolume, mul_comm]

theorem sphere_mass (d : ℕ) [NeZero d] :
    (volume : Measure (Domain d)).toSphere univ = ENNReal.ofReal (d * unitVolume d) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ofReal_unitVolume]

theorem polar_ball (c : Domain d) (R : ℝ) {f : Domain d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in ball c R, f y) =
      ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (d-1)) *
        ∫⁻ w : S, f (c + r • (w : Domain d)) ∂σ := by
  rw [← lintegral_indicator measurableSet_ball,
    Extension.Ball.Density.polar_center c (hf.indicator measurableSet_ball),
    show Ioo (0 : ℝ) R = Iio R ∩ Ioi 0 by ext; simp [and_comm],
    ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h (w : S) : c + r • (w : Domain d) ∈ ball c R ↔ r < R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere w,
      Real.norm_of_nonneg (mem_Ioi.mp hr).le, mul_one]
  by_cases hr' : r < R
  · rw [indicator_of_mem (show r ∈ Iio R from hr')]
    exact congrArg (_ * ·) (lintegral_congr fun w ↦ indicator_of_mem ((h w).mpr hr') _)
  · have hh (w : S) : (ball c R).indicator f (c + r • (w : Domain d)) = 0 :=
      indicator_of_notMem (mt (h w).mp hr') _
    simp only [indicator_of_notMem (show r ∉ Iio R from hr'), hh, lintegral_zero, mul_zero]

omit [NeZero d] in
theorem radial_scale (c : Domain d) (w : S) {r : ℝ} (hr : 0 < r) :
    radial c (c + r • (w : Domain d)) = r ^ (1 - (d : ℝ)) := by
  rw [radial, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere w,
    Real.norm_of_nonneg hr.le, mul_one]

theorem radial_polar (c : Domain d) (R : ℝ) {f : Domain d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y in ball c R, ENNReal.ofReal (radial c y) * f y) =
      ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ w : S, f (c + r • (w : Domain d)) ∂σ := by
  rw [polar_ball (f := fun y ↦ ENNReal.ofReal (radial c y) * f y) c R ((radial_measurable c).ennreal_ofReal.mul hf)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr' := hr.1
  simp_rw [radial_scale _ _ hr.1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ r ^ (d-1)), ← Real.rpow_natCast,
    Nat.cast_sub (NeZero.one_le : 1 ≤ d), Nat.cast_one, ← Real.rpow_add hr.1,
    sub_add_sub_cancel, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

theorem gt_one (hp : (d : ℝ) < p) : 1 < p :=
  lt_of_le_of_lt (by exact_mod_cast (NeZero.one_le : 1 ≤ d)) hp

theorem exponent_pos (hp : (d : ℝ) < p) : 0 < exponent d p :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans (gt_one hp))).mpr hp)

theorem power_pos (hp : (d : ℝ) < p) : 0 < power d p.conjExponent := by
  have hh := sub_pos.mpr (gt_one hp)
  unfold power Real.conjExponent
  rw [← mul_div_assoc, sub_pos, div_lt_iff₀ hh]
  linarith

theorem constant_nonneg (hp : (d : ℝ) < p) : 0 ≤ constant d p := by
  have hv := unitVolume_pos d
  have hb := power_pos hp
  unfold constant
  positivity

theorem power_exponent (hp : (d : ℝ) < p) :
    power d p.conjExponent * (1 / p.conjExponent) = exponent d p := by
  have hq := Real.HolderConjugate.conjExponent (gt_one hp)
  unfold power exponent
  rw [sub_mul, one_div, mul_assoc ((d : ℝ) - 1), mul_inv_cancel₀ hq.symm.pos.ne', mul_one]
  rw [show p.conjExponent⁻¹ = 1 - p⁻¹ by linarith [hq.inv_add_inv_eq_one], div_eq_mul_inv]
  ring

/-- The polar calculation of the kernel integral before taking the q-th root. -/
theorem radial_power_integral (c : Domain d) (hR : 0 < R) (hq : 0 < q)
    (hb : 0 < power d q) :
    (∫⁻ y in ball c R, ENNReal.ofReal (radial c y) ^ q) =
      ENNReal.ofReal (d * unitVolume d / power d q * R ^ (power d q)) := by
  have hv := unitVolume_pos d
  rw [polar_ball c R ((radial_measurable c).ennreal_ofReal.pow_const q)]
  calc
    _ = ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal ((d : ℝ) * unitVolume d) *
        ENNReal.ofReal (r ^ (power d q - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hr' := hr.1
      simp_rw [radial_scale _ _ hr']
      rw [lintegral_const, sphere_mass, mul_comm _ (ENNReal.ofReal (↑d * unitVolume d)),
        mul_left_comm, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
        Nat.cast_sub (NeZero.one_le : 1 ≤ d), Nat.cast_one, ← Real.rpow_mul hr'.le,
        ← Real.rpow_add hr']
      congr 3
      unfold power
      ring
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, integral_radius hR hb,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

theorem radial_power_norm (c : Domain d) (hR : 0 < R) (hp : (d : ℝ) < p) :
    (∫⁻ y in ball c R, ENNReal.ofReal (radial c y) ^ p.conjExponent) ^ (1 / p.conjExponent) =
      ENNReal.ofReal (d * unitVolume d * constant d p * R ^ exponent d p) := by
  have hq := (Real.HolderConjugate.conjExponent (gt_one hp)).symm.pos
  have hb := power_pos hp
  have hv := unitVolume_pos d
  have hd : 0 < (d : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  rw [radial_power_integral c hR hq hb,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR.le, power_exponent hp,
    constant, mul_inv_cancel_left₀ (by positivity : (d : ℝ) * unitVolume d ≠ 0)]

end Curvature.Sobolev.Morrey
