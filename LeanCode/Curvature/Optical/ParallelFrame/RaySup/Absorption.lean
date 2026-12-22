import Curvature.Optical.ParallelFrame.RaySup.Compact

/-!
# Absorbing the square of the maximal fourth norm

For `st:fm096-1:ray-sup` the real arithmetic is applied only to a
finite maximal norm. The bound is uniform in the compact support.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X time slab xt)

def estimate (i a g : ℝ) := (2:ℝ)^(1/4:ℝ)*i + √12*√a*√g

theorem estimate_nonneg {i a g : ℝ} (hi : 0 ≤ i) : 0 ≤ estimate i a g := by
  unfold estimate
  positivity

theorem absorb {i a g x : ℝ} (hi : 0 ≤ i) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (h : x^4 ≤ i^4 + 12*x^2*a*g) : x ≤ estimate i a g := by
  have he (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : u^4 + v^4 ≤ (u+v)^4 := by
    nlinarith only [show 0 ≤ u*v^3 by positivity,show 0 ≤ v*u^3 by positivity,
      show 0 ≤ u^2*v^2 by positivity]
  have hs (r : ℝ) (hr : 0 ≤ r) : √r ^ 4 = r^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hr]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (estimate_nonneg hi)
  unfold estimate
  refine le_trans ?_ (he _ _ (by positivity) (by positivity))
  rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (1/4:ℝ)*↑(4:ℕ) = 1 by norm_num,Real.rpow_one,hs 12 (by norm_num),hs a ha,hs g hg]
  nlinarith only [h,sq_nonneg (x^2-12*a*g)]

theorem of_power {X I A G : ℝ≥0∞} {i a g : ℝ} (hx : X < ⊤)
    (hi : 0 ≤ i) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hI : I ≤ ENNReal.ofReal i) (hA : A ≤ ENNReal.ofReal a) (hG : G ≤ ENNReal.ofReal g)
    (h : X^4 ≤ I^4 + 12*X^2*A*G) : X ≤ ENNReal.ofReal (estimate i a g) := by
  have he : X ^ 4 ≤ ENNReal.ofReal i ^ 4 + 12 * X ^ 2 * ENNReal.ofReal a * ENNReal.ofReal g :=
    h.trans (add_le_add (pow_le_pow_left' hI 4) (mul_le_mul' (mul_le_mul_right hA _) hG))
  have hh := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_pow,ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hi,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hg,
    ENNReal.toReal_ofNat] at hh
  exact (ENNReal.ofReal_toReal hx.ne).symm.trans_le
    (ENNReal.ofReal_le_ofReal (absorb hi ha hg hh))

theorem compact {s : ℝ} {u a g : Field} {K : Set X} {I A G : ℝ}
    (hs : 0 < s) (hu : ContDiffOn ℝ 1 u (strip s)) (hn : ∀ z ∈ strip s, 0 ≤ u z)
    (hk : IsCompact K) (hoff : ∀ t ∈ Icc 0 s, ∀ x ∉ K, u (t,x) = 0)
    (hg : ContinuousOn g (strip s)) (hb : ∀ z ∈ strip s, |dt s u z| ≤ g z)
    (ha : ContinuousOn a (strip s))
    (hd : ∀ t ∈ Icc 0 s, ∀ x, ‖fderiv ℝ (fun y => u (t,y)) x‖ ≤ a (t,x))
    (hi : 0 ≤ I) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (h₀ : eLpNorm (initial u) 4 volume ≤ ENNReal.ofReal I)
    (h₁ : eLpNorm a 2 (slab s) ≤ ENNReal.ofReal A)
    (h₂ : eLpNorm g 2 (slab s) ≤ ENNReal.ofReal G) :
    xt s 4 ⊤ u ≤ ENNReal.ofReal (estimate I A G) :=
  of_power (finite_maximum hs hu.continuousOn hk hoff)
    hi hA hG h₀ h₁ h₂ (fourth_power hs hu hn hk hoff hg hb ha hd)

end Curvature.Optical.RaySup
