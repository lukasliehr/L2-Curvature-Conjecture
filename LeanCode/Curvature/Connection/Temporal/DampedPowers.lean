import Curvature.Sobolev.Three
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Regularized powers as energy tests

For `st:fd040-2:exterior-paths`. With `P(y) = τ² + y²` the functions `y P(y)^(-κ)`, `0 ≤ κ ≤ 1/2`,
are smooth and their derivatives lie between `(1-2κ) P^(-κ)` and `P^(-κ)`. For fixed `τ > 0` both
bounds are finite, so composition preserves the space `{z ∈ L⁶ : Dz ∈ L²}`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Temporal.EnergyTest

open Sobolev (Domain classicalGradient Gradient axis HasWeakGradient)

/-- The regularized square `P(y) = τ² + y²`. -/
def base (τ y : ℝ) : ℝ := τ ^ 2 + y ^ 2

/-- The regularized power `y P(y)^(-κ)`. -/
def damped (τ κ y : ℝ) : ℝ := y * base τ y ^ (-κ)

/-- The derivative of the regularized power. -/
def slope (τ κ y : ℝ) : ℝ := base τ y ^ (-κ) * (1 - 2 * κ * (y ^ 2 / base τ y))

variable {τ κ : ℝ}

theorem base_pos (hτ : 0 < τ) (y : ℝ) : 0 < base τ y := by
  unfold base
  positivity

theorem sq_le_base (τ y : ℝ) : y ^ 2 ≤ base τ y := le_add_of_nonneg_left (sq_nonneg τ)

theorem tau_le_base (τ y : ℝ) : τ ^ 2 ≤ base τ y := le_add_of_nonneg_right (sq_nonneg y)

theorem damped_smooth (hτ : 0 < τ) (κ : ℝ) : ContDiff ℝ ∞ (damped τ κ) :=
  contDiff_id.mul ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne
    fun y => (base_pos hτ y).ne')

theorem damped_deriv (hτ : 0 < τ) (κ y : ℝ) : HasDerivAt (damped τ κ) (slope τ κ y) y := by
  have hP := base_pos hτ y
  have h := ((hasDerivAt_pow 2 y).const_add (τ ^ 2)).rpow_const (p := -κ) (Or.inl hP.ne')
  refine ((hasDerivAt_id y).mul h).congr_deriv ?_
  change 1 * base τ y ^ (-κ) + y * (_ * -κ * base τ y ^ (-κ - 1)) = slope τ κ y
  rw [Real.rpow_sub_one hP.ne',slope]
  field_simp
  push_cast
  ring

theorem base_rpow (hτ : 0 < τ) (hκ : 0 ≤ κ) (y : ℝ) : base τ y ^ (-κ) ≤ (τ ^ 2) ^ (-κ) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (tau_le_base τ y) (neg_nonpos.mpr hκ)

theorem slope_bounds (hτ : 0 < τ) (hκ : κ ∈ Icc (0:ℝ) (1/2)) (y : ℝ) :
    (1 - 2 * κ) * base τ y ^ (-κ) ≤ slope τ κ y ∧ slope τ κ y ≤ base τ y ^ (-κ) ∧
      0 ≤ slope τ κ y := by
  have hP := base_pos hτ y
  have h₀ : 0 ≤ base τ y ^ (-κ) := Real.rpow_nonneg hP.le _
  have h₁ : 0 ≤ y ^ 2 / base τ y := by positivity
  have h₂ : y ^ 2 / base τ y ≤ 1 := (div_le_one hP).mpr (sq_le_base τ y)
  have h₃ : 2 * κ * (y ^ 2 / base τ y) ≤ 2 * κ :=
    mul_le_of_le_one_right (by linarith [hκ.1]) h₂
  have h₄ : 0 ≤ 2 * κ * (y ^ 2 / base τ y) := mul_nonneg (by linarith [hκ.1]) h₁
  refine ⟨?_,?_,?_⟩
  · rw [slope,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) h₀
  · exact mul_le_of_le_one_right h₀ (by linarith)
  · exact mul_nonneg h₀ (by linarith [hκ.2])

theorem damped_bound (hτ : 0 < τ) (hκ : 0 ≤ κ) (y : ℝ) :
    |damped τ κ y| ≤ (τ ^ 2) ^ (-κ) * |y| := by
  rw [damped,abs_mul,abs_of_nonneg (Real.rpow_nonneg (base_pos hτ y).le _),mul_comm]
  exact mul_le_mul_of_nonneg_right (base_rpow hτ hκ y) (abs_nonneg y)

section Compose

variable {z : Domain 3 → ℝ}

theorem gradient_damped (hτ : 0 < τ) (κ : ℝ) (hz : ContDiff ℝ ∞ z) (x : Domain 3) :
    classicalGradient (fun x => damped τ κ (z x)) x =
      slope τ κ (z x) • classicalGradient z x := by
  have h := (damped_deriv hτ κ (z x)).comp_hasFDerivAt x (hz.differentiable (by simp) x).hasFDerivAt
  refine PiLp.ext fun j => ?_
  change fderiv ℝ (fun x => damped τ κ (z x)) x (axis j) = _
  rw [show fderiv ℝ (fun x => damped τ κ (z x)) x = slope τ κ (z x) • fderiv ℝ z x from h.fderiv]
  rfl

theorem gradient_continuous {f : Domain 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (classicalGradient f) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- Regularized powers of an energy function are energy functions. -/
theorem damped_energy (hτ : 0 < τ) (hκ : κ ∈ Icc (0:ℝ) (1/2)) (hz : ContDiff ℝ ∞ z)
    (h₆ : MemLp z 6 volume) (h₂ : MemLp (classicalGradient z) 2 volume) :
    ContDiff ℝ ∞ (fun x => damped τ κ (z x)) ∧ MemLp (fun x => damped τ κ (z x)) 6 volume ∧
      MemLp (classicalGradient fun x => damped τ κ (z x)) 2 volume := by
  have hs : ContDiff ℝ ∞ fun x => damped τ κ (z x) := (damped_smooth hτ κ).comp hz
  refine ⟨hs,h₆.of_le_mul hs.continuous.aestronglyMeasurable
    (.of_forall fun x => damped_bound hτ hκ.1 (z x)),
    h₂.of_le_mul (c := (τ ^ 2) ^ (-κ)) (gradient_continuous hs).aestronglyMeasurable
      (.of_forall fun x => ?_)⟩
  rw [gradient_damped hτ κ hz,norm_smul]
  obtain ⟨_,h₁,h₀⟩ := slope_bounds hτ hκ (z x)
  rw [Real.norm_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_right (h₁.trans (base_rpow hτ hκ.1 _)) (norm_nonneg _)

end Compose

end Curvature.Connection.Temporal.EnergyTest
