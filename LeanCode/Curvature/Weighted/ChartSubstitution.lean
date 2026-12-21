import Curvature.Weighted.Products.Gradient
import Curvature.Geometry.HarmonicBackground.Integration

/-!
# Weighted squares under a chart change

For `st:fd204-1:weighted-substitution`, the change of variables applies
to a nonnegative integrand with no finiteness assumption. In fact the
pointwise comparison holds for every real weight exponent between
minus one and one, and only injectivity and differentiability of the
forward map are needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted

variable {F : X → X} {Ω V : Set X} {J₀ W₀ m : ℝ} {x : X}

theorem chart_weight_power (hW : 1 ≤ W₀) (hm : m ∈ Icc (-1:ℝ) 1)
    (h : W₀⁻¹ * weight x ≤ weight (F x) ∧ weight (F x) ≤ W₀ * weight x) :
    weight (F x) ^ m ≤ W₀ * weight x ^ m := by
  have hw := zero_lt_one.trans_le hW
  have hx := weight_pos x
  have hy := weight_pos (F x)
  rcases le_total 0 m with h₀|h₀
  · have hh := Real.rpow_le_rpow hy.le h.2 h₀
    rw [Real.mul_rpow hw.le hx.le] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hW hm.2).trans_eq (Real.rpow_one _)) (by positivity))
  · have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < W₀⁻¹ * weight x) h.1 h₀
    rw [Real.mul_rpow (by positivity) hx.le,Real.inv_rpow hw.le,← Real.rpow_neg hw.le] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hW (neg_le.mpr hm.1)).trans_eq (Real.rpow_one _))
      (by positivity))

variable {E : Type*} [NormedAddCommGroup E]

theorem weighted_substitution (ho : IsOpen Ω) (hf : DifferentiableOn ℝ F Ω)
    (hi : InjOn F Ω) (hs : F '' Ω = V) (hJ : 1 ≤ J₀) (hW : 1 ≤ W₀)
    (hd : ∀ x ∈ Ω, |(fderiv ℝ F x).det| ≤ J₀)
    (hw : ∀ x ∈ Ω, W₀⁻¹ * weight x ≤ weight (F x) ∧ weight (F x) ≤ W₀ * weight x)
    (hm : m ∈ Icc (-1:ℝ) 1) (B : X → E) :
    (∫⁻ y in V, ENNReal.ofReal (weight y ^ (2*m) * ‖B y‖^2)) ≤
      ENNReal.ofReal (J₀*W₀^2) *
        ∫⁻ x in Ω, ENNReal.ofReal (weight x ^ (2*m) * ‖B (F x)‖^2) := by
  rw [← hs,HarmonicBackground.open_substitution ho ho.measurableSet Subset.rfl hf hi,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  have hj := zero_lt_one.trans_le hJ
  have hx := weight_pos z
  have hy := weight_pos (F z)
  have he (y) : weight y ^ (2*m) = (weight y ^ m)^2 := by
    rw [two_mul,Real.rpow_add (weight_pos y),sq]
  rw [← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul (by positivity),
    he,he,mul_assoc J₀,← mul_assoc (W₀^2),← mul_pow W₀]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (hd z hz)
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (chart_weight_power hW hm (hw z hz)) 2)
      (sq_nonneg _)) (by positivity) hj.le)

theorem weighted_substitution_chart (e : OpenPartialHomeomorph X X)
    (hf : ContDiffOn ℝ 1 e e.source) (hJ : 1 ≤ J₀) (hW : 1 ≤ W₀)
    (hd : ∀ x ∈ e.source, |(fderiv ℝ e x).det| ≤ J₀)
    (hw : ∀ x ∈ e.source, W₀⁻¹ * weight x ≤ weight (e x) ∧ weight (e x) ≤ W₀ * weight x)
    (hm : m ∈ ({-1,0,1} : Set ℝ)) (B : X → E) :
    (∫⁻ y in e.target, ENNReal.ofReal (weight y ^ (2*m) * ‖B y‖^2)) ≤
      ENNReal.ofReal (J₀*W₀^2) *
        ∫⁻ x in e.source, ENNReal.ofReal (weight x ^ (2*m) * ‖B (e x)‖^2) := by
  refine weighted_substitution e.open_source (hf.differentiableOn one_ne_zero) e.injOn
    e.image_source_eq_target hJ hW hd hw ?_ B
  simp only [mem_insert_iff,mem_singleton_iff] at hm
  rcases hm with rfl|rfl|rfl <;> norm_num

end Curvature.Weighted
