import Curvature.DivCurl.Recovery.Absorption

/-!
# Rank-independent smallness in graph absorption

For `jet:trace`, the fourth norm is interpolated between the second
and sixth norms. All constants are kept outside the smallness tests.
The case split cancels a power of the input only when it is positive.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.JetTrace

def cost (b k c d : ℝ) := max (2*b) ((2*k)^4 * c * d^3)

theorem absorb {i j u b k c d : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hb : 0 ≤ b)
    (hh : i ≤ b*j + k*u) (hint : u^4 ≤ c*j*(d*i)^3) :
    i ≤ cost b k c d * j := by
  rcases le_or_gt i (2*b*j) with h|h
  · exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hj)
  have hpos : 0 < i := lt_of_le_of_lt (by positivity) h
  have he : i ≤ (2*k)*u := by linarith
  have hw : i^4 ≤ ((2*k)^4 * c * d^3 * j)*i^3 := by
    refine (pow_le_pow_left₀ hi he 4).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ (2*k)^4)).trans_eq (by ring)
  rw [show i^4 = i*i^3 by ring] at hw
  exact (le_of_mul_le_mul_right hw (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hj)

theorem interpolate {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 4 μ ^ 4 ≤ eLpNorm f 2 μ * eLpNorm f 6 μ ^ 3 := by
  rw [eLpNorm_congr_ae hf.ae_eq_mk,eLpNorm_congr_ae (p := 2) hf.ae_eq_mk,
    eLpNorm_congr_ae (p := 6) hf.ae_eq_mk]
  exact DivCurl.Recovery.four_six hf.measurable_mk

theorem absorb_ennreal {i j u : ℝ≥0∞} {b k c d : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hi : i < ⊤) (hj : j < ⊤)
    (hh : i ≤ ENNReal.ofReal b*j + ENNReal.ofReal k*u)
    (hint : u^4 ≤ ENNReal.ofReal c*j*(ENNReal.ofReal d*i)^3) :
    i ≤ ENNReal.ofReal (cost b k c d)*j := by
  have hu : u < ⊤ := by
    have H := hint.trans_lt (by finiteness)
    by_contra! h
    rw [top_unique h,ENNReal.top_pow (by decide)] at H
    exact lt_irrefl _ H
  have h₀ : 0 ≤ cost b k c d := (mul_nonneg (by norm_num) hb).trans (le_max_left _ _)
  have h₁ := ENNReal.toReal_mono (by finiteness) hh
  have h₂ := ENNReal.toReal_mono (by finiteness) hint
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hb,ENNReal.toReal_ofReal hk] at h₁
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal hd] at h₂
  rw [← ENNReal.toReal_le_toReal hi.ne (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_ofReal h₀]
  exact absorb ENNReal.toReal_nonneg ENNReal.toReal_nonneg hb h₁ h₂

end Curvature.Registration.JetTrace
