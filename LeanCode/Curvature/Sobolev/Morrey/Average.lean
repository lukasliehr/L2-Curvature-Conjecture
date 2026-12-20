import Curvature.Sobolev.Morrey.Radial
import Curvature.Extension.Ball.Density.Array
import Curvature.Sobolev.ThreeSmooth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Average deviation on balls

A line segment estimate is bounded by the integral over the full radius.
Integrating directions before radii yields the coefficient `R^d / d`
in the average estimate, without a change at the center.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Real Topology

namespace Curvature.Sobolev.Morrey

open Curvature.Extension.Ball.Density (norm_apply_le_first)

variable {d : ℕ} {R p : ℝ} {E : Type*} [NormedAddCommGroup E]

def deviation (u : Domain d → E) (x : Domain d) (R : ℝ) :=
  ∫⁻ y in ball x R, ‖u y - u x‖ₑ

def weightedIntegral (g : Domain d → E) (x : Domain d) (R : ℝ) :=
  ∫⁻ y in ball x R, ENNReal.ofReal (radial x y) * ‖g y‖ₑ

variable [NormedSpace ℝ E] {u : Domain d → E}

local notation "S" => Metric.sphere (0 : Domain d) 1
local notation "σ" => Measure.toSphere (volume : Measure (Domain d))

private theorem line_bound (hu : ContDiff ℝ 1 u) (x : Domain d) (w : S)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) R) :
    ‖u (x + r • (w : Domain d)) - u x‖ₑ ≤
      ∫⁻ t in Ioo (0 : ℝ) R, ‖classicalGradient u (x + t • (w : Domain d))‖ₑ := by
  let l := fun t : ℝ ↦ x + t • (w : Domain d)
  have hc : ContDiff ℝ 1 (u ∘ l) := hu.comp (by unfold l; fun_prop)
  have he := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hc.contDiffOn hr.1.le
  have he' : (u ∘ l) 0 = u x := by simp [l]
  rw [he', ← restrict_Ioo_eq_restrict_Icc] at he
  apply he.trans
  apply le_trans _ (lintegral_mono_set (Ioo_subset_Ioo le_rfl hr.2.le))
  refine lintegral_mono fun t ↦ enorm_le_iff_norm_le.mpr ?_
  have hd : HasDerivAt l (w : Domain d) t := by
    simpa only [one_smul] using
      (((hasDerivAt_id' t).smul_const (w : Domain d)).const_add x)
  rw [((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd).deriv]
  exact (norm_apply_le_first _ _).trans_eq (by rw [norm_eq_of_mem_sphere w, mul_one]; rfl)

variable [NeZero d]

theorem deviation_bound (hu : ContDiff ℝ 1 u) (x : Domain d) (hR : 0 < R) :
    deviation u x R ≤ ENNReal.ofReal (R ^ d / d) * weightedIntegral (classicalGradient u) x R := by
  have hm := (classicalGradient_continuous hu).enorm.measurable
  have hm' : Measurable (fun y ↦ ‖u y - u x‖ₑ) :=
    (hu.continuous.sub continuous_const).enorm.measurable
  have hd : 0 < (d : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  let A := fun w : S ↦
    ∫⁻ t in Ioo (0 : ℝ) R, ‖classicalGradient u (x + t • (w : Domain d))‖ₑ
  have hA : (∫⁻ w, A w ∂σ) = weightedIntegral (classicalGradient u) x R := by
    rw [weightedIntegral, radial_polar x R hm]
    apply lintegral_lintegral_swap
    have hc := classicalGradient_continuous hu
    fun_prop
  have he : (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (d-1))) = ENNReal.ofReal (R ^ d / d) := by
    apply Eq.trans _ ((integral_radius hR hd).trans (by rw [Real.rpow_natCast]))
    exact lintegral_congr fun r ↦ by
      rw [← Real.rpow_natCast, Nat.cast_sub (NeZero.one_le : 1 ≤ d), Nat.cast_one]
  rw [deviation, polar_ball x R hm', ← hA, ← he]
  calc
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (d-1)) * ∫⁻ w, A w ∂σ := by
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ mul_le_mul_right ?_ _
      exact lintegral_mono fun w ↦ line_bound hu x w hr
    _ = _ := lintegral_mul_const _ (by fun_prop)

omit [NeZero d] [NormedSpace ℝ E] in
theorem weighted_integral_holder {g : Domain d → E} {s : Set (Domain d)}
    {q : ℝ} (hpq : p.HolderConjugate q) (hg : Measurable fun y ↦ ‖g y‖ₑ)
    (x : Domain d) :
    (∫⁻ y in s, ENNReal.ofReal (radial x y) * ‖g y‖ₑ) ≤
      (∫⁻ y in s, ENNReal.ofReal (radial x y) ^ q) ^ (1 / q) *
      eLpNorm g (ENNReal.ofReal p) volume := by
  apply (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq.symm
    (radial_measurable x).ennreal_ofReal.aemeasurable hg.aemeasurable).trans
  apply mul_le_mul_right
  apply le_trans _ (eLpNorm_mono_measure g (Measure.restrict_le_self (s := s)))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hpq.nonneg]

theorem deviation_morrey (hu : ContDiff ℝ 1 u) (x : Domain d) (hR : 0 < R)
    (hp : (d : ℝ) < p) :
    deviation u x R ≤ volume (ball x R) *
      (ENNReal.ofReal (constant d p * R ^ exponent d p) *
        eLpNorm (classicalGradient u) (ENNReal.ofReal p) volume) := by
  have hc := constant_nonneg hp
  have hv := unitVolume_pos d
  have hd : 0 < (d : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  apply (deviation_bound hu x hR).trans
  apply (mul_le_mul_right (weighted_integral_holder (s := ball x R)
    (Real.HolderConjugate.conjExponent (gt_one hp))
    (classicalGradient_continuous hu).enorm.measurable x) _).trans_eq
  rw [radial_power_norm _ hR hp, ball_volume _ hR, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

omit [NormedSpace ℝ E] in
theorem field_average {u : Domain d → E} (hu : Continuous u) (x : Domain d) (hp : 1 < p) :
    (∫⁻ y in ball x 1, ‖u y‖ₑ) ≤ volume (ball x 1) *
      (ENNReal.ofReal (unitVolume d ^ (-1 / p : ℝ)) * eLpNorm u (ENNReal.ofReal p) volume) := by
  have hq := Real.HolderConjugate.conjExponent hp
  have hv := unitVolume_pos d
  let μ := (volume : Measure (Domain d)).restrict (ball x 1)
  have he := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hq.symm
    (aemeasurable_const (b := (1 : ℝ≥0∞))) hu.enorm.measurable.aemeasurable
  simp only [one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, Pi.mul_apply, μ] at he
  apply he.trans
  rw [← mul_assoc, ball_volume x one_pos, one_pow, mul_one,
    ENNReal.ofReal_rpow_of_nonneg hv.le (one_div_nonneg.mpr hq.symm.nonneg),
    ← ENNReal.ofReal_mul hv.le]
  have hi : 1 / p.conjExponent = 1 + (-1 / p) := by
    rw [one_div, neg_div, one_div]
    linarith [hq.inv_add_inv_eq_one]
  rw [hi, Real.rpow_add hv, Real.rpow_one]
  apply mul_le_mul_right
  apply le_trans _ (eLpNorm_mono_measure u (Measure.restrict_le_self (s := ball x 1)))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq.pos).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.nonneg]

end Curvature.Sobolev.Morrey
