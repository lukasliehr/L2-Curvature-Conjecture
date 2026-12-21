import Curvature.Weighted.ExteriorCutoff.Size
import Curvature.Extension.Ball.Density.Shell

/-!
# Weighted L² estimates at each derivative order

In `st:fd204-1:exterior-cutoff` the pointwise estimates are integrated
on the given exterior. The product and both ordered derivatives vanish
outside it, so their whole-space sizes are unchanged by this restriction.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.ExteriorCutoff

open Sobolev (axis classicalGradient Gradient)
open Elliptic (classicalHessian classicalGradient_smooth)
open FilledMetric (χ χR θR)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {r : ℝ} {x : X}

open Extension.Ball.Density (D₁ D₂ H_apply)

variable {Ω : Region} {s : ℕ} {d : ℝ}

theorem cut_off_closed (hr : 1 < r) (hf : ContDiffOn ℝ ∞ f (exterior 1)) (hx : ‖x‖ ≤ r) :
    cut r f x = 0 ∧ D₁ (cut r f) x = 0 ∧ D₂ (cut r f) x = 0 := by
  have hc := cut_smooth hr hf
  let Z := {y | cut r f y = 0} ∩ ({y | D₁ (cut r f) y = 0} ∩ {y | D₂ (cut r f) y = 0})
  have hz : IsClosed Z := (isClosed_eq hc.continuous continuous_const).inter
    ((isClosed_eq (Extension.Ball.Density.D₁_continuous hc) continuous_const).inter
      (isClosed_eq (Extension.Ball.Density.D₂_continuous hc) continuous_const))
  have hs : Metric.ball (0:X) r ⊆ Z := by
    intro y hy
    have hh := cut_zero (f := f) (zero_lt_one.trans hr) (mem_ball_zero_iff.mp hy)
    have he := constant_derivatives hh
    exact ⟨hh.eq_of_nhds,he.1,(hessian_at hc.contDiffAt).symm.trans he.2⟩
  have hh := closure_minimal hs hz
  rw [closure_ball (0:X) (zero_lt_one.trans hr).ne'] at hh
  exact hh (mem_closedBall_zero_iff.mpr hx)

variable {ρ : ℝ}

local notation "U" => exterior ρ

theorem restrict_size (hf : ∀ x ∉ U, f x = 0) (d : ℝ) :
    size ⊤ d f = size U d f := by
  have hh : Function.support (powWeight d f) ⊆ (U : Set X) := by
    refine Function.support_subset_iff'.mpr fun y hy => ?_
    rw [powWeight,hf y hy,smul_zero]
  rw [size,size,vol_top]
  exact (eLpNorm_restrict_eq_of_support_subset hh).symm

def length (d : ℝ) (f : X → E) (x : X) := ‖powWeight d f x‖

theorem length_meas (hf : ContinuousOn f Ω) (d : ℝ) :
    AEStronglyMeasurable (length d f) (vol Ω) :=
  (((powWeight_smooth d).continuous.continuousOn.smul hf).aestronglyMeasurable
    Ω.isOpen.measurableSet).norm

theorem length_size (Ω : Region) (d : ℝ) (f : X → E) :
    eLpNorm (length d f) 2 (vol Ω) = size Ω d f := eLpNorm_norm _

theorem length_bound {b : X → ℝ} (hb : ∀ x ∈ Ω, length d f x ≤ b x) :
    size Ω d f ≤ eLpNorm b 2 (vol Ω) := by
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  exact (hb y hy).trans (le_abs_self _)

variable (hr : 1 < r) (hf : ContDiffOn ℝ ∞ f (exterior 1))
    (hρ : 1 ≤ ρ) (hr' : ρ ≤ r)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x, weight x * ‖classicalGradient (χR r) x‖ ≤ C)
    (hh : ∀ x, weight x^2 * ‖classicalHessian (χR r) x‖ ≤ C)

include hr hf hρ hr'

omit hρ in
theorem value_size (d : ℝ) : size ⊤ d (cut r f) ≤ size U d f := by
  rw [restrict_size (fun y hy => (cut_off_closed hr hf ((le_of_not_gt hy).trans hr')).1),← length_size U d f]
  apply length_bound
  intro y _
  rw [length,length,powWeight_norm,powWeight_norm]
  exact mul_le_mul_of_nonneg_left (norm_cut r f y) (Real.rpow_pos_of_pos (weight_pos y) _).le

include hC hg

theorem first_size_bound (d : ℝ) :
    size ⊤ (d+1) (D₁ (cut r f)) ≤
      size U (d+1) (D₁ f) + ENNReal.ofReal C * size U d f := by
  rw [restrict_size (fun y hy => (cut_off_closed hr hf ((le_of_not_gt hy).trans hr')).2.1)]
  have hs : ContDiffOn ℝ ∞ f U := hf.mono fun _ hy => hρ.trans_lt hy
  have hm := length_meas (D₁_smooth hs).continuousOn (d+1)
  have hn := (length_meas hs.continuousOn d).const_smul C
  refine (length_bound (b := length (d+1) (D₁ f) + C • length d f) ?_).trans
    ((eLpNorm_add_le hm hn (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans_eq ?_)
  · intro y hy
    have hp := weight_pos y
    have hw := Real.rpow_pos_of_pos hp (d+1)
    have hd := Real.rpow_pos_of_pos hp d
    simp only [length,Pi.add_apply,Pi.smul_apply,smul_eq_mul,powWeight_norm]
    apply (mul_le_mul_of_nonneg_left (first_product (hs.contDiffAt ((exterior ρ).isOpen.mem_nhds hy)) r)
      hw.le).trans
    rw [Real.rpow_add hp d,Real.rpow_one,mul_add]
    refine add_le_add le_rfl ?_
    calc
      _ = (weight y * ‖classicalGradient (χR r) y‖) * (weight y^d * ‖f y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hg y) (by positivity)
  · rw [eLpNorm_const_smul,Real.enorm_of_nonneg hC,length_size,length_size]

include hh

theorem second_size_bound :
    size ⊤ 1 (D₂ (cut r f)) ≤ size U 1 (D₂ f) +
      (2 * ENNReal.ofReal C) * size U 0 (D₁ f) + ENNReal.ofReal C * size U (-1) f := by
  rw [restrict_size (fun y hy => (cut_off_closed hr hf ((le_of_not_gt hy).trans hr')).2.2)]
  have hs : ContDiffOn ℝ ∞ f U := hf.mono fun _ hy => hρ.trans_lt hy
  have hc : ContinuousOn (D₂ f) U := fun _ hy =>
    (Extension.Ball.Density.continuousAt_D₂
      (hs.contDiffAt ((exterior ρ).isOpen.mem_nhds hy))).continuousWithinAt
  have hm := length_meas hc 1
  have hn := (length_meas (D₁_smooth hs).continuousOn 0).const_smul (2*C)
  have ho := (length_meas hs.continuousOn (-1)).const_smul C
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  refine (length_bound (b := (length 1 (D₂ f) + (2*C) • length 0 (D₁ f)) + C • length (-1) f)
    ?_).trans ((eLpNorm_add_le (hm.add hn) ho hp).trans
      ((add_le_add (eLpNorm_add_le hm hn hp) le_rfl).trans_eq ?_))
  · intro y hy
    have hw := weight_pos y
    simp only [length,Pi.add_apply,Pi.smul_apply,smul_eq_mul,powWeight_norm,Real.rpow_one,
      Real.rpow_zero,one_mul,Real.rpow_neg_one]
    apply (mul_le_mul_of_nonneg_left (second_product (hs.contDiffAt ((exterior ρ).isOpen.mem_nhds hy)) r)
      hw.le).trans
    rw [mul_add,mul_add]
    refine add_le_add (add_le_add le_rfl ?_) ?_
    · calc
        _ = 2 * (weight y * ‖classicalGradient (χR r) y‖) * ‖D₁ f y‖ := by ring
        _ ≤ _ := by gcongr; exact hg y
    · calc
        _ = weight y^2 * ‖classicalHessian (χR r) y‖ * ((weight y)⁻¹ * ‖f y‖) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hh y) (by positivity)
  · rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg hC,
      Real.enorm_of_nonneg (by positivity : 0 ≤ 2*C),ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat,length_size,length_size,length_size]

end Curvature.Weighted.ExteriorCutoff
