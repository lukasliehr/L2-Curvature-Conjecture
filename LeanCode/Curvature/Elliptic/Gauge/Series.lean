import Curvature.Calculus.PowerSeries
import Curvature.Elliptic.Gauge.Algebra
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Operator series dominated by the exponential series

For Lemma `st:coulomb-restart:remainder`. A power series with coefficients at most `1/n!` defines
a smooth function on every real Banach algebra. Its differences satisfy
`‖f(a) - f(b)‖ ≤ e^L ‖a - b‖` for `‖a‖, ‖b‖ ≤ L`, and it is preserved by continuous linear maps
which intertwine all powers. For the commutator the series with coefficients `1/n!` and
`1/(n+1)!` are the actions `Y ↦ e^{-z}Ye^z` and `Y ↦ ∫₀¹ e^{-sz}Ye^{sz} ds`.
-/

open Filter MeasureTheory Set NormedSpace
open scoped ContDiff Topology Interval Nat
noncomputable section

namespace Curvature.Elliptic.Gauge

section Series

variable {A B E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedRing B] [NormedAlgebra ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ → ℝ}

/-- The sum of a power series. -/
def series (c : ℕ → ℝ) (T : A) : A := ∑' n, c n • T ^ n

/-- The coefficients are at most those of the exponential series. -/
def Dominated (c : ℕ → ℝ) : Prop := ∀ n, |c n| ≤ ((n ! : ℝ))⁻¹

/-- The coefficients of the exponential. -/
def expCoeff (n : ℕ) : ℝ := ((n ! : ℝ))⁻¹

/-- The coefficients of the mean value of the exponential. -/
def meanCoeff (n : ℕ) : ℝ := (((n + 1) ! : ℝ))⁻¹

theorem expCoeff_dominated : Dominated expCoeff := fun _ =>
  (abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))).le

theorem meanCoeff_dominated : Dominated meanCoeff := fun n => by
  rw [meanCoeff, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact inv_anti₀ (Nat.cast_pos.mpr n.factorial_pos)
    (Nat.cast_le.mpr (Nat.factorial_le n.le_succ))

theorem series_norm_summable (hc : Dominated c) (T : A) : Summable fun n => ‖c n • T ^ n‖ := by
  refine (exponential_summable T).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)

variable [CompleteSpace A] [CompleteSpace B]

theorem series_hasSum (hc : Dominated c) (T : A) : HasSum (fun n => c n • T ^ n) (series c T) :=
  (series_norm_summable hc T).of_norm.hasSum

/-- The sum is smooth. -/
theorem series_smooth (hc : Dominated c) : ContDiff ℝ ∞ (series c : A → A) := by
  refine contDiff_iff_contDiffAt.mpr fun T => ?_
  have hρ : 0 < ‖T‖ + 1 := by positivity
  have hs : Summable fun n => |c n| * (‖T‖ + 1) ^ n := by
    refine (Real.summable_pow_div_factorial (‖T‖ + 1)).of_nonneg_of_le
      (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hρ.le _)) fun n => ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (hc n) (pow_nonneg hρ.le _)
  exact (PowerSeries.smooth_series (A := A) hρ hs).1.contDiffAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one _)))

/-- Continuous linear maps which agree on all powers agree on the sums. -/
theorem series_transfer (hc : Dominated c) {T : A} {S : B} (f : A →L[ℝ] E) (g : B →L[ℝ] E)
    (h : ∀ n, f (T ^ n) = g (S ^ n)) : f (series c T) = g (series c S) := by
  refine (f.hasSum (series_hasSum hc T)).unique ((g.hasSum (series_hasSum hc S)).congr_fun ?_)
  intro n
  rw [map_smul, map_smul, h]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem power_sub_le {a b : A} {L : ℝ} (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) (n : ℕ) :
    ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ (n + 1) * L ^ n * ‖a - b‖ := by
  have hL : 0 ≤ L := (norm_nonneg _).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have he : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) =
        a ^ (n + 1) * (a - b) + (a ^ (n + 1) - b ^ (n + 1)) * b := by
      rw [pow_succ a (n + 1), pow_succ b (n + 1)]
      noncomm_ring
    have h₁ : ‖a ^ (n + 1) * (a - b)‖ ≤ L ^ (n + 1) * ‖a - b‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_pow_le' a n.succ_pos).trans
        (pow_le_pow_left₀ (norm_nonneg _) ha _)) (norm_nonneg _))
    have h₂ : ‖(a ^ (n + 1) - b ^ (n + 1)) * b‖ ≤ (n + 1) * L ^ n * ‖a - b‖ * L :=
      (norm_mul_le _ _).trans (mul_le_mul ih hb (norm_nonneg _) ((norm_nonneg _).trans ih))
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
    push_cast
    ring

/-- The difference of two sums. -/
theorem series_sub_le (hc : Dominated c) {a b : A} {L : ℝ} (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) :
    ‖series c a - series c b‖ ≤ Real.exp L * ‖a - b‖ := by
  have hL : 0 ≤ L := (norm_nonneg _).trans ha
  have hs := (series_hasSum hc a).sub (series_hasSum hc b)
  have h₀ := (hasSum_nat_add_iff' 1).mpr hs
  have hz : series c a - series c b - ∑ i ∈ Finset.range 1, (c i • a ^ i - c i • b ^ i) =
      series c a - series c b := by simp
  rw [hz] at h₀
  have he : HasSum (fun n : ℕ => L ^ n / n ! * ‖a - b‖) (Real.exp L * ‖a - b‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp L).mul_right _
  rw [← h₀.tsum_eq]
  refine tsum_of_norm_bounded he fun n => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  have hf : (0:ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hn : (0:ℝ) < n + 1 := by positivity
  refine (mul_le_mul (hc (n + 1)) (power_sub_le ha hb n) (norm_nonneg _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans (le_of_eq ?_)
  rw [Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp

omit [CompleteSpace A] in
theorem series_exp (T : A) : series expCoeff T = exp T := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  rfl

/-- The mean value of the exponential. -/
theorem series_mean (T : A) : series meanCoeff T = ∫ s in (0:ℝ)..1, exp (s • T) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := 1) (F := fun n (s : ℝ) => expCoeff n • (s • T) ^ n) (f := fun s : ℝ => exp (s • T))
    (fun n _ => ‖expCoeff n • T ^ n‖) (fun n => Continuous.aestronglyMeasurable (by fun_prop))
    (fun n => .of_forall fun s hs => ?_) (.of_forall fun _ _ =>
      series_norm_summable expCoeff_dominated T) intervalIntegrable_const
    (.of_forall fun s _ => by
      rw [← series_exp]
      exact series_hasSum expCoeff_dominated (s • T))
  · refine (series_hasSum meanCoeff_dominated T).unique (h.congr_fun fun n => ?_)
    have hi : (fun s : ℝ => expCoeff n • (s • T) ^ n) = fun s => s ^ n • (expCoeff n • T ^ n) := by
      funext s
      rw [smul_pow, smul_comm]
    rw [hi, intervalIntegral.integral_smul_const, integral_pow, smul_smul]
    congr 1
    rw [meanCoeff, expCoeff, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp
    simp
  · have hs' : |s| ≤ 1 := by
      rw [uIoc_of_le zero_le_one] at hs
      rw [abs_of_nonneg hs.1.le]
      exact hs.2
    rw [smul_pow, norm_smul, norm_smul, norm_smul, norm_pow, Real.norm_eq_abs s]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (abs_nonneg _) hs')) (norm_nonneg _)

end Series

section Commutator

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The negative commutator `Y ↦ Yz - zY`. -/
def adjoint (z : A) : A →L[ℝ] A :=
  (ContinuousLinearMap.mul ℝ A).flip z - ContinuousLinearMap.mul ℝ A z

theorem adjoint_apply (z Y : A) : adjoint z Y = Y * z - z * Y := rfl

theorem adjoint_smul (s : ℝ) (z : A) : adjoint (s • z) = s • adjoint z := by
  refine ContinuousLinearMap.ext fun Y => ?_
  rw [_root_.smul_apply, adjoint_apply, adjoint_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem left_pow (z : A) (n : ℕ) (Y : A) : (ContinuousLinearMap.mul ℝ A z ^ n) Y = z ^ n * Y := by
  induction n generalizing Y with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_assoc]
    exact ih (z * Y)

theorem right_pow (z : A) (n : ℕ) (Y : A) :
    ((ContinuousLinearMap.mul ℝ A).flip z ^ n) Y = Y * z ^ n := by
  induction n generalizing Y with
  | zero => rw [pow_zero, pow_zero, mul_one]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ', ← mul_assoc]
    exact ih (Y * z)

variable [CompleteSpace A]

theorem exp_left (z Y : A) : exp (ContinuousLinearMap.mul ℝ A z) Y = exp z * Y := by
  rw [← series_exp, ← series_exp z]
  exact series_transfer expCoeff_dominated (ContinuousLinearMap.apply ℝ A Y)
    ((ContinuousLinearMap.mul ℝ A).flip Y) fun n => left_pow z n Y

theorem exp_right (z Y : A) : exp ((ContinuousLinearMap.mul ℝ A).flip z) Y = Y * exp z := by
  rw [← series_exp, ← series_exp z]
  exact series_transfer expCoeff_dominated (ContinuousLinearMap.apply ℝ A Y)
    (ContinuousLinearMap.mul ℝ A Y) fun n => right_pow z n Y

/-- The exponential of the commutator is the conjugation. -/
theorem series_adjoint (z Y : A) : series expCoeff (adjoint z) Y = C z Y := by
  have hc : Commute ((ContinuousLinearMap.mul ℝ A).flip z) (ContinuousLinearMap.mul ℝ A (-z)) :=
    ContinuousLinearMap.ext fun Y => mul_assoc (-z) Y z
  have he : adjoint z =
      (ContinuousLinearMap.mul ℝ A).flip z + ContinuousLinearMap.mul ℝ A (-z) := by
    rw [adjoint, map_neg, sub_eq_add_neg]
  letI : NormedAlgebra ℚ (A →L[ℝ] A) := .restrictScalars ℚ ℝ _
  rw [series_exp, he, NormedSpace.exp_add_of_commute hc, C_apply]
  change exp ((ContinuousLinearMap.mul ℝ A).flip z) (exp (ContinuousLinearMap.mul ℝ A (-z)) Y) = _
  rw [exp_left, exp_right]

/-- The mean value of the conjugations. -/
theorem series_adjoint_mean (z Y : A) : series meanCoeff (adjoint z) Y = M z Y := by
  have hi : IntervalIntegrable (fun s : ℝ => exp (s • adjoint z)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact exp_smooth.continuous.comp (continuous_id.smul continuous_const)
  rw [series_mean, M_apply]
  refine (ContinuousLinearMap.intervalIntegral_apply hi Y).trans ?_
  refine intervalIntegral.integral_congr fun s _ => ?_
  change exp (s • adjoint z) Y = _
  rw [← adjoint_smul, ← series_exp, series_adjoint, C_apply]

end Commutator
end Curvature.Elliptic.Gauge
