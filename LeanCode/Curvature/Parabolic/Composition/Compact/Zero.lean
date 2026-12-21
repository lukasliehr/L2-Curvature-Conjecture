import Curvature.Measure.BallVolume
import Curvature.Parabolic.Composition.Compact.Costs
import Curvature.Parabolic.Composition.Compact.Identity

/-!
# The disk and the zeroth order estimate

On the disk the coefficient may differ from its exterior value by
twice the uniform bound. The change in the jet at fixed spatial
position is estimated using its Lipschitz bound on the convex jet ball.
-/

open Set Filter MeasureTheory
open scoped ENNReal Real InnerProductSpace SchwartzMap LineDeriv
noncomputable section

namespace Curvature.Parabolic.Composition.Compact

open Sobolev (Domain axis)
open Sobolev.Product (size size_nonneg size_mono size_zero size_succ_sq jet dot c c_nonneg)
open Metric
open scoped ContDiff

variable {G : X × Z → ℝ} {y₀ y₁ : X} {r ρ A R : ℝ} {k : ℕ} {q p : 𝓢(X,Z)}

theorem disk (u : 𝓢(X,ℝ)) (hr : 0 < r) (ha : 0 ≤ A) (hb : ∀ y, ‖u y‖ ≤ 2*A)
    (hz : ∀ y, r < ‖y-y₀‖ → u y = 0) : size 0 u ≤ 2 * √π * A * r := by
  have he : eLpNorm u 2 volume ≤
      eLpNorm ((closedBall y₀ r).indicator (fun _ => 2*A)) 2 volume := by
    refine eLpNorm_mono fun y => ?_
    by_cases h : y ∈ closedBall y₀ r
    · rw [indicator_of_mem h,Real.norm_of_nonneg (show 0 ≤ 2*A by positivity)]
      exact hb y
    rw [hz y (by simpa [mem_closedBall,dist_eq_norm] using h),norm_zero]
    exact norm_nonneg _
  rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by simp),
    Real.enorm_of_nonneg (by positivity),ENNReal.toReal_ofNat,
    EuclideanSpace.volume_closedBall_fin_two,← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at he
  rw [size_zero]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq ?_
  rw [ENNReal.toReal_ofReal (by positivity),← Real.sqrt_eq_rpow,Real.sqrt_mul (by positivity),
    Real.sqrt_sq hr.le]
  ring

theorem on_disk (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r) (hr : 0 < r)
    (hρ : 0 < ρ) (hA : 0 ≤ A) (h : Bound G k ρ A)
    (hq : HasCompactSupport q) (hqρ : ∀ y, ‖q y‖ ≤ ρ)
    (hz : ∀ y, r < ‖y-y₀‖ → G (y,q y) = G (y₁,0)) :
    size 0 (apply G q hG he hq) ≤ 2 * √π * A * r := by
  refine disk (y₀ := y₀) _ hr hA (fun y => ?_) (fun y hy => ?_)
  · rw [apply_eq,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.value _ _ (hqρ y))
      (h.value _ _ (by simpa using hρ.le)))
  rw [apply_eq,hz y hy,sub_self]

theorem zero_difference (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (hA : 0 ≤ A) (h : Bound G (k+1) ρ A)
    (hq : HasCompactSupport q) (hqρ : ∀ y, ‖q y‖ ≤ ρ)
    (hp : HasCompactSupport p) (hpρ : ∀ y, ‖p y‖ ≤ ρ) :
    size 0 (apply G q hG he hq - apply G p hG he hp) ≤ 3*A * size 4 (q-p) := by
  refine (size_pointwise _ (q-p) (show 0 ≤ 3*A by positivity) (fun y => ?_)).trans
    (mul_le_mul_of_nonneg_left (size_mono (Nat.zero_le _) _) (by positivity))
  change ‖(G (y,q y) - G (y₁,0)) - (G (y,p y) - G (y₁,0))‖ ≤ 3*A * ‖q y - p y‖
  rw [sub_sub_sub_cancel_right]
  exact h.lipschitz hG y (hqρ y) (hpρ y)

theorem base_budget (hr : 0 < r) (hA : 0 ≤ A) (R : ℝ) :
    2 * √π * A * r ≤ budget 0 A r R ∧ 3 * A ≤ budget 0 A r R := by
  simp only [budget,factor,pow_zero,mul_one]
  have h₀ : 0 ≤ 2 * √π * A * r := by positivity
  have h₁ : 0 ≤ 2 * √π * A := by positivity
  have h₂ : 0 ≤ A * r := by positivity
  constructor <;> linarith

theorem zero_bound (hG : ContDiff ℝ ∞ G) (he : Exterior G y₀ y₁ r)
    (hr : 0 < r) (hρ : 0 < ρ) (hA : 0 ≤ A) (h : Bound G 1 ρ A)
    (hq : HasCompactSupport q) (hqρ : ∀ y, ‖q y‖ ≤ ρ) (hqR : size 4 q ≤ R) :
    size 0 (apply G q hG he hq) ≤ budget 0 A r R * (1+R) := by
  have hz : HasCompactSupport (⇑(0 : 𝓢(X,Z))) := HasCompactSupport.zero
  have hzρ (y : X) : ‖(0 : 𝓢(X,Z)) y‖ ≤ ρ := by simpa using hρ.le
  let v := apply G 0 hG he hz
  have hv : size 0 v ≤ 2 * √π * A * r :=
    on_disk hG he hr hρ hA h hz hzρ (fun y hy => he y hy 0)
  have hd := zero_difference hG he hA h hq hqρ hz hzρ
  rw [sub_zero] at hd
  obtain ⟨hl,hu⟩ := base_budget hr hA R
  rw [show apply G q hG he hq = v + (apply G q hG he hq - v) by abel,
    mul_add,mul_one]
  exact (size_add _ _ _).trans (add_le_add (hv.trans hl)
    (hd.trans (mul_le_mul hu hqR (size_nonneg _ _) ((by positivity : 0 ≤ 3*A).trans hu))))

end Curvature.Parabolic.Composition.Compact
