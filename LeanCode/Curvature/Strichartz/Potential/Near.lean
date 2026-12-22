import Curvature.Strichartz.Potential.Basic
import Curvature.Strichartz.Maximal.Averages

/-!
# Dyadic estimate for the near part of the Riesz potential

In `st:strichartz-abs-a:hedberg` each annulus uses the radius
of its outer ball in the average. The outer sphere is null. The
geometric series can be summed in the extended reals, including
when the maximal function is infinite.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strichartz

def radius (R : ℝ) (j : ℕ) := (2 : ℝ)⁻¹ ^ j * R

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α R : ℝ}

def nearCost (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (α : ℝ) :=
  (2 : ℝ) ^ ((finrank ℝ E : ℝ) - α) * omega E / (1 - 2 ^ (-α))

theorem ratio_lt (ha : 0 < α) : (2 : ℝ) ^ (-α) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ha)

theorem nearCost_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ha : 0 < α) :
    0 < nearCost E α :=
  div_pos (mul_pos (by positivity) (omega_pos E)) (sub_pos.mpr (ratio_lt ha))

theorem radius_pos (hR : 0 < R) (j : ℕ) : 0 < radius R j := by
  unfold radius
  positivity

theorem radius_power (hR : 0 < R) (α : ℝ) (j : ℕ) :
    radius R j ^ α = R ^ α * ((2 : ℝ) ^ (-α)) ^ j := by
  rw [radius,Real.mul_rpow (by positivity) hR.le,mul_comm,
    ← Real.rpow_natCast_mul (by positivity),mul_comm (j:ℝ),
    Real.rpow_mul_natCast (by positivity),Real.rpow_neg_eq_inv_rpow]

theorem annulus_factor (hR : 0 < R) (α : ℝ) (d : ℕ) (j : ℕ) (ω : ℝ) :
    (radius R j / 2) ^ (α - d) * (ω * radius R j ^ d) =
      (2 : ℝ) ^ ((d:ℝ) - α) * ω * R ^ α * (2 ^ (-α)) ^ j := by
  have hr := radius_pos hR j
  rw [Real.div_rpow hr.le (by norm_num),div_eq_mul_inv,
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),neg_sub,
    ← Real.rpow_natCast (radius R j) d]
  have hh : radius R j ^ (α - d) * radius R j ^ (d:ℝ) = radius R j ^ α := by
    rw [← Real.rpow_add hr,sub_add_cancel]
  rw [mul_assoc ((2 : ℝ) ^ ((d:ℝ)-α) * ω),← radius_power hR,← hh]
  ac_rfl

def annulus (x : E) (R : ℝ) (j : ℕ) :=
  closedBall x (radius R j) \ ball x (radius R j / 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem annulus_cover (x : E) (hR : 0 < R) {y : E} (hy : y ∈ ball x R) (hne : y ≠ x) :
    y ∈ ⋃ j, annulus x R j := by
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one
    (div_pos (dist_pos.mpr hne) hR) ((div_le_one hR).mpr (mem_ball.mp hy).le)
    (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
  refine mem_iUnion.mpr ⟨j,mem_closedBall.mpr ((div_le_iff₀ hR).mp h₂),?_⟩
  have hh := (lt_div_iff₀ hR).mp h₁
  rw [pow_succ,mul_right_comm] at hh
  exact mt mem_ball.mp (not_lt.mpr ((show radius R j / 2 =
    (2:ℝ)⁻¹ ^ j * R * 2⁻¹ from div_eq_mul_inv _ _).trans_le hh.le))

variable [Nontrivial E]

theorem annulus_le (hd : α < finrank ℝ E) (f : E → ℂ) (x : E) (hR : 0 < R) (j : ℕ) :
    (∫⁻ y in annulus x R j, ENNReal.ofReal (kernel α (x-y)) * ‖f y‖ₑ) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((finrank ℝ E : ℝ)-α) * omega E * R ^ α) *
        ENNReal.ofReal ((2 ^ (-α)) ^ j) * maximal f x := by
  let r := radius R j
  have hr : 0 < r := radius_pos hR j
  let C := (r/2) ^ (α - finrank ℝ E)
  have hc : 0 ≤ C := Real.rpow_nonneg (half_pos hr).le _
  have hm : volume.restrict (annulus x R j) ≤ volume.restrict (ball x r) := by
    apply Measure.restrict_mono_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume x r)] with y hy
    intro h
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp h.1) (fun h => hy (mem_sphere.mpr h)))
  have hb : (∫⁻ y in annulus x R j, ENNReal.ofReal (kernel α (x-y)) * ‖f y‖ₑ) ≤
      ∫⁻ y in annulus x R j, ENNReal.ofReal C * ‖f y‖ₑ := by
    refine setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_ball) fun y hy => ?_
    have hy' : r/2 ≤ ‖x-y‖ := by
      rw [← dist_eq_norm,dist_comm]
      exact not_lt.mp (mt mem_ball.mpr hy.2)
    rw [kernel_away α (norm_pos_iff.mp ((half_pos hr).trans_le hy'))]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (half_pos hr) hy' (sub_nonpos.mpr hd.le))) _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hb
  refine hb.trans ((mul_le_mul_right ((lintegral_mono' hm le_rfl).trans (on_ball f hr x)) _).trans_eq ?_)
  have hω := omega_pos E
  rw [ball_volume x hr,mul_left_comm,mul_comm (maximal f x),
    ← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (by positivity),annulus_factor hR]

theorem near (ha : 0 < α) (hd : α < finrank ℝ E) (f : E → ℂ) (x : E) (hR : 0 < R) :
    (∫⁻ y in ball x R, ENNReal.ofReal (kernel α (x-y)) * ‖f y‖ₑ) ≤
      ENNReal.ofReal (nearCost E α * R ^ α) * maximal f x := by
  have hm : volume.restrict (ball x R) ≤ volume.restrict (⋃ j, annulus x R j) := by
    apply Measure.restrict_mono_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) x)] with y hy
    exact fun h => annulus_cover x hR h hy
  refine ((lintegral_mono' hm le_rfl).trans (lintegral_iUnion_le _ _)).trans
    ((ENNReal.tsum_le_tsum (annulus_le hd f x hR)).trans_eq ?_)
  have hω := omega_pos E
  have hg := hasSum_geometric_of_lt_one (by positivity) (ratio_lt ha)
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hg.summable,hg.tsum_eq,
    ← ENNReal.ofReal_mul (by positivity)]
  exact congrArg (fun c : ℝ => ENNReal.ofReal c * maximal f x) (by unfold nearCost; ring)

end Curvature.Strichartz
