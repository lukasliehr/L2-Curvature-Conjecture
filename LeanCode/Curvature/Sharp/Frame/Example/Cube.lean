import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The scalar obstruction to smoothness

The example in Definition 23.29 (`st:sharp-b:setting`)
has a twice continuously differentiable entry whose second
derivative has unequal slopes at zero.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Sharp.Frame.Example

def h (x : ℝ) := |x|^3
def dh (x : ℝ) := 3 * x * |x|

private theorem zero_slope (f : ℝ → ℝ) (hf : ContinuousAt f 0) (he : f 0 = 0) :
    HasDerivAt (fun t => t * f t) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hl : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have hl := hf.continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
    unfold ContinuousWithinAt at hl
    rwa [he] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp [smul_eq_mul,inv_mul_cancel_left₀ ht]

theorem first (x : ℝ) : HasDerivAt h (dh x) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · convert! (hasDerivAt_abs_neg hx).pow 3 using 1
    simp [dh,abs_of_neg hx]
    ring
  · have he : h = fun t => t * (t * |t|) := by
      funext t
      rw [h,pow_succ,sq_abs,sq,mul_assoc]
    rw [he,show dh 0 = 0 by simp [dh]]
    exact zero_slope _ (by fun_prop) (by simp)
  · convert! (hasDerivAt_abs_pos hx).pow 3 using 1
    simp [dh,abs_of_pos hx]
    ring

theorem second (x : ℝ) : HasDerivAt dh (6 * |x|) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · convert! ((hasDerivAt_id' x).const_mul 3).mul (hasDerivAt_abs_neg hx) using 1
    simp [abs_of_neg hx]
    ring
  · have he : dh = fun t => t * (3 * |t|) := by funext t; unfold dh; ring
    rw [he,abs_zero,mul_zero]
    exact zero_slope _ (by fun_prop) (by simp)
  · convert! ((hasDerivAt_id' x).const_mul 3).mul (hasDerivAt_abs_pos hx) using 1
    simp [abs_of_pos hx]
    ring

theorem regular : ContDiff ℝ 2 h := by
  rw [show (2 : ℕ∞ω) = 1+1 from rfl,contDiff_succ_iff_deriv]
  refine ⟨fun x => (first x).differentiableAt,by simp,?_⟩
  rw [show deriv h = dh from funext fun x => (first x).deriv,contDiff_one_iff_deriv]
  refine ⟨fun x => (second x).differentiableAt,?_⟩
  rw [show deriv dh = fun t => 6 * |t| from funext fun t => (second t).deriv]
  fun_prop

theorem obstruction : ¬ContDiffAt ℝ 3 h 0 := by
  intro hh
  have hh' : ContDiffAt ℝ 2 (deriv h) 0 := hh.derivWithin le_rfl
  rw [show deriv h = dh from funext fun x => (first x).deriv] at hh'
  have he : ContDiffAt ℝ 1 (deriv dh) 0 := hh'.derivWithin le_rfl
  rw [show deriv dh = fun t => 6 * |t| from funext fun t => (second t).deriv] at he
  have hd := (he.differentiableAt one_ne_zero).const_mul (6:ℝ)⁻¹
  apply not_differentiableAt_abs_zero
  have hf : (fun t : ℝ => (6:ℝ)⁻¹ * (6 * |t|)) = abs := by
    funext t
    rw [inv_mul_cancel_left₀ (by norm_num : (6:ℝ) ≠ 0)]
  rwa [hf] at hd

end Curvature.Sharp.Frame.Example
