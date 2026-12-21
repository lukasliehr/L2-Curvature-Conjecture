import Curvature.Sobolev.Gradient
import Curvature.Sharp.Setting.Basic
import Curvature.Calculus.LayerCake
import Curvature.Calculus.Powers
import Curvature.Sobolev.IntegralPlancherel

/-!
# Plane Sobolev exponents

For `st:sharp:sobolev`, the frequency radius includes the factor
2π. All numerical constants below use this convention.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal NNReal Real Topology InnerProductSpace SchwartzMap ComplexConjugate
noncomputable section

namespace Curvature.Sharp.PlaneSobolev
open Curvature.Sobolev (L2Class Hs Gradient HasWeakGradient Complexified weight)

variable {s t a b : ℝ} {E : Type*} [NormedAddCommGroup E]


def p (s : ℝ) := 2/(1-s)
def q (s : ℝ) := 2/(1+s)
def D (s : ℝ) := 1/(2 * √(π * (1-s)))
def C (s : ℝ) := (4*p s/(p s-2)) ^ (1 / p s) * (2*D s)^s
def radius (ξ : X) := 2*π*‖ξ‖

@[fun_prop] theorem continuous_radius : Continuous radius := by unfold radius; fun_prop

theorem radius_nonneg (ξ : X) : 0 ≤ radius ξ := by unfold radius; positivity

theorem radius_le (ξ : X) : radius ξ ≤ weight ξ := by
  apply le_of_sq_le_sq _ (Sobolev.weight_pos _).le
  rw [Sobolev.weight_sq,radius]
  nlinarith

theorem radius_pos {ξ : X} (hξ : ξ ≠ 0) : 0 < radius ξ := by
  unfold radius
  positivity

theorem two_lt_p (hs : s ∈ Ioo (0:ℝ) 1) : 2 < p s := by
  rw [p,lt_div_iff₀ (sub_pos.mpr hs.2)]
  linarith [hs.1]

theorem p_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < p s := by linarith [two_lt_p hs]

theorem one_lt_q (hs : s ∈ Ioo (0:ℝ) 1) : 1 < q s := by
  rw [q,lt_div_iff₀ (by linarith [hs.1] : 0 < 1+s)]
  linarith [hs.2]

theorem q_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < q s := by linarith [one_lt_q hs]

theorem dual_exponents (hs : s ∈ Ioo (0:ℝ) 1) : Real.HolderConjugate (p s) (q s) := by
  refine ⟨?_,p_pos hs,q_pos hs⟩
  rw [p,q,inv_div,inv_div]
  ring

theorem p_mul (hs : s ∈ Ioo (0:ℝ) 1) : p s * (1-s) = 2 := div_mul_cancel₀ _ (sub_pos.mpr hs.2).ne'

theorem p_sub_mul (hs : s ∈ Ioo (0:ℝ) 1) : (1-s)*(p s-2) = s*2 := by
  linarith only [p_mul hs]

theorem p_sub (hs : s ∈ Ioo (0:ℝ) 1) : p s-2 = s*p s := by linarith only [p_mul hs]

theorem D_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < D s := by
  have := sub_pos.mpr hs.2
  unfold D
  positivity

theorem C_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < C s := by
  have := D_pos hs
  have := p_pos hs
  have := sub_pos.mpr (two_lt_p hs)
  unfold C
  positivity

theorem norm_power {r : ℝ} (hr : 0 < r) (u : X → E) :
    eLpNorm u (ENNReal.ofReal r) volume ^ r = ∫⁻ x, ‖u x‖ₑ ^ r := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le, one_div, ENNReal.rpow_inv_rpow hr.ne']

theorem norm_two (u : X → E) : eLpNorm u 2 volume ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  simpa only [ENNReal.ofReal_ofNat,ENNReal.rpow_two] using
    norm_power (by norm_num : (0:ℝ) < 2) u

def homogeneousWeight [NormedSpace ℝ E] (s : ℝ) (u : X → E) (ξ : X) := radius ξ ^ s • u ξ

end Curvature.Sharp.PlaneSobolev
