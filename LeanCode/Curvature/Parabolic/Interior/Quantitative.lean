import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Numerical inequalities at the interior maximum

For `st:fd023-2:buffer-hessian`, M is the maximum of ψ⁴H²/q.
At its maximizer the function ψ⁴H² − M q has maximum zero. We
estimate its differential inequality without differentiating
a reciprocal, retaining half the negative Hessian square to
absorb the derivative of the cutoff.
-/

open Set
noncomputable section

namespace Curvature.Parabolic.Interior

def lowerCost (K : ℝ) := 2*K^2 + 2*K^4
def upperCost (K : ℝ) := 3*K + 4*K^2
def driftCost (K B : ℝ) := (9 + 2*K) * B
def totalCost (K B : ℝ) :=
  lowerCost K + upperCost K + 4*driftCost K B + (128*B)^2
def quarticCost (K B : ℝ) := 4 * K^2 * totalCost K B
def threshold (K B : ℝ) := min 1 (1/(2*quarticCost K B))
def rootCost (K B : ℝ) := 1 + 6*quarticCost K B

variable {K B η σ H X q M p Y : ℝ}

theorem cost_pos (hK : 1 ≤ K) (hB : 0 ≤ B) : 0 < quarticCost K B := by
  have hk := zero_lt_one.trans_le hK
  unfold quarticCost totalCost lowerCost upperCost driftCost
  positivity

theorem threshold_mem (hK : 1 ≤ K) (hB : 0 ≤ B) : threshold K B ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min zero_lt_one (one_div_pos.mpr (mul_pos two_pos (cost_pos hK hB))),min_le_left _ _⟩

theorem lower_estimate (η H K : ℝ) :
    H^2/2 - lowerCost K * η^2 ≤ H^2 - 2 * (K * η) * (K * (η + H)) := by
  unfold lowerCost
  nlinarith only [sq_nonneg (H-2*K^2*η)]

theorem upper_estimate (hK : 1 ≤ K) (hσ : σ = 0 ∨ σ = 1) (η H X : ℝ) :
    2*H*(K*((1+σ*H)*X + η + H + σ*H^3)) - X^2 ≤
      upperCost K * (η^2+H^2+σ*H^4) - X^2/2 := by
  have hk := zero_le_one.trans hK
  have ha := mul_nonneg hk (sq_nonneg (H-η))
  have hb := mul_nonneg (sq_nonneg K) (sq_nonneg η)
  have hc := mul_nonneg hk (sq_nonneg η)
  unfold upperCost
  rcases hσ with rfl|rfl
  · nlinarith only [sq_nonneg (X-2*K*H),sq_nonneg (K*H),ha,hb,hc]
  · nlinarith only [sq_nonneg (X-2*K*H*(1+H)),sq_nonneg (K*H*(1-H)),ha,hb,hc,
      mul_nonneg hk (sq_nonneg (H^2))]

theorem absorb_cross (p H X B : ℝ) :
    128*B*p^3*H*X ≤ p^4*X^2/2 + (128*B)^2*p^2*H^2 :=
  by nlinarith only [sq_nonneg (p^2*X - 128*B*p*H),sq_nonneg (128*B*p*H)]

theorem absorb_quartic (hK : 1 ≤ K) (hB : 0 ≤ B) (hη : η ≤ 1) (hs : 0 ≤ σ*η)
    (hδ : σ*η ≤ threshold K B) : quarticCost K B * η^2 * σ ≤ 1/2 := by
  have hc := cost_pos hK hB
  have ha := (le_div_iff₀ (mul_pos two_pos hc)).mp (hδ.trans (min_le_right _ _))
  have hb := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs hη) hc.le
  nlinarith only [ha,hb]

theorem quartic (hK : 1 ≤ K) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η ≤ 1)
    (hs : 0 ≤ σ*η) (hδ : σ*η ≤ threshold K B)
    (he : Y^4 ≤ quarticCost K B * η^2 * (η^2 + Y^2 + Y^3 + σ*Y^4)) :
    Y ≤ rootCost K B * η := by
  have hc := cost_pos hK hB
  by_cases hy : Y ≤ η
  · exact hy.trans (le_mul_of_one_le_left hη.le (le_add_of_nonneg_right (by positivity)))
  have ht := le_of_not_ge hy
  have hpos := hη.trans_le ht
  have hu := mul_le_mul_of_nonneg_right (absorb_quartic hK hB hη' hs hδ) (show 0 ≤ Y^4 by positivity)
  have hv : η^2 * (η^2 + Y^2 + Y^3) ≤ 3 * η * Y^3 := by
    have ha := pow_le_pow_left₀ hη.le ht 2
    have hb := mul_le_mul_of_nonneg_left ha (sq_nonneg η)
    have hd := mul_le_mul_of_nonneg_right ht (show 0 ≤ η*Y^2 by positivity)
    have hf := mul_le_mul_of_nonneg_right hη' (show 0 ≤ η*Y^3 by positivity)
    nlinarith only [hb,hd,hf]
  have hw := mul_le_mul_of_nonneg_left hv hc.le
  apply le_of_mul_le_mul_right _ (show 0 < Y^3 by positivity)
  unfold rootCost
  nlinarith only [he,hu,hw,show 0 ≤ η*Y^3 by positivity]

theorem maximum_ratio (hK : 1 ≤ K) (hB : 0 ≤ B) (hη : 0 < η) (hη' : η ≤ 1)
    (hs : 0 ≤ σ*η) (hδ : σ*η ≤ threshold K B) (hp : p ∈ Icc (0:ℝ) 1)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hq : η^2 ≤ q) (hq' : q ≤ 2*K^2*η^2)
    (he : p^4*H^2 = M*q)
    (hi : M*H^2/2 ≤ totalCost K B * (η^2 + (p*H)^2 + (p*H)^3 + σ*(p*H)^4)) :
    M ≤ rootCost K B ^ 2 := by
  have hz : p*H ≤ rootCost K B * η := by
    apply quartic hK hB hη hη' hs hδ
    have ha := mul_le_mul_of_nonneg_right hq' (show 0 ≤ M*H^2 by positivity)
    have hb := mul_le_mul_of_nonneg_left hi (show 0 ≤ 4*K^2*η^2 by positivity)
    unfold quarticCost
    nlinarith only [ha,hb,congrArg (· * H^2) he]
  have ha := mul_le_mul_of_nonneg_left hq hM
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.1 hp.2 (by decide : 2 ≤ 4))
    (sq_nonneg H)
  have hc := pow_le_pow_left₀ (mul_nonneg hp.1 hH) hz 2
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hη)
  nlinarith only [ha,hb,hc,he]

end Curvature.Parabolic.Interior
