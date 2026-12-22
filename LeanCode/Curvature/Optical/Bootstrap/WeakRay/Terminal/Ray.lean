import Curvature.Optical.Bootstrap.WeakRay.Terminal.Regularity

/-!
# The lapse-weighted integral and the squared ray norm

For `st:fd112-2:weak-ray` the pointwise comparison does not require
a bound on the cutoff. The square of the essential supremum is
finite for a compact cutoff by the lower bound and compactness of
the terminal field.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff time Q xt)
open Sharp.Frame (ListSpace)
open Heat (Profiles)

variable {s K₀ h η : ℝ} {C : Cutoff} {p : Profiles} (A : SmallFace C p K₀ h η s)
    {r : ℕ} {θ : X → ℝ} {F : PlaneEvent → ListSpace r}

theorem terminal_ray (θ : X → ℝ) (hF : ContinuousOn F (Planar.strip s)) (x : X) :
    eLpNorm (fun t => θ x • F (t,x)) 2 (time s) ^ 2 ≤ 2 * ‖terminal A θ F x‖ₑ ∧
    ‖terminal A θ F x‖ₑ ≤ eLpNorm (fun t => θ x • F (t,x)) 2 (time s) ^ 2 := by
  let v (t : ℝ) := θ x • F (t,x)
  let f (t : ℝ) := A.setting.n (t,x) * ‖v t‖ ^ 2
  have hc : ContinuousOn v (Icc 0 s) := (continuousOn_const (c := θ x)).smul (RaySup.ray hF x)
  have hi : ContinuousOn f (Icc 0 s) :=
    (RaySup.ray A.setting.n_smooth.continuousOn x).mul (hc.norm.pow 2)
  have hn : ∀ᵐ t ∂time s, 0 ≤ f t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg ((by norm_num : (0:ℝ) ≤ 1 / 2).trans
      (A.lapse_value (q := (t,x)) (ClosedData.mem ht)).1) (sq_nonneg _)
  have h : ‖terminal A θ F x‖ₑ = ∫⁻ t, ENNReal.ofReal (f t) ∂time s := by
    change ‖∫ t, f t ∂time s‖ₑ = _
    rw [Real.enorm_of_nonneg (integral_nonneg_of_ae hn)]
    exact ofReal_integral_eq_lintegral_ofReal hi.integrableOn_Icc hn
  change eLpNorm v 2 (time s) ^ 2 ≤ _ ∧ _ ≤ eLpNorm v 2 (time s) ^ 2
  rw [h,RaySup.sq_norm,← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  constructor
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hl := (A.lapse_value (q := (t,x)) (ClosedData.mem ht)).1
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    have hb : ‖v t‖ ^ 2 ≤ 2 * f t := by
      unfold f
      nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (‖v t‖))]
    exact (ENNReal.ofReal_le_ofReal hb).trans_eq (by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat])
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _)
      (A.lapse_value (q := (t,x)) (ClosedData.mem ht)).2)

theorem terminal_lower (θ : X → ℝ) (hF : ContinuousOn F (Planar.strip s)) :
    Q s (fun z => θ z.2 • F z) ^ 2 ≤ 2 * eLpNorm (terminal A θ F) ⊤ volume := by
  let v (x : X) := eLpNorm (fun t => θ x • F (t,x)) 2 (time s)
  have he : eLpNorm (fun x => v x ^ 2) ⊤ volume = Q s (fun z => θ z.2 • F z) ^ 2 := by
    change _ = eLpNorm v ⊤ volume ^ 2
    simpa only [ENNReal.rpow_two,enorm_eq_self,ENNReal.ofReal_ofNat,
      ENNReal.top_mul (by norm_num : (2:ℝ≥0∞) ≠ 0)] using
      eLpNorm_enorm_rpow (μ := volume) (p := ⊤) v (by norm_num : (0:ℝ) < 2)
  rw [← he,eLpNorm_exponent_top,eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [enorm_ae_le_eLpNormEssSup (terminal A θ F) volume] with x hx
  rw [enorm_eq_self]
  exact (terminal_ray A θ hF x).1.trans (mul_le_mul_right hx _)

include A in
theorem terminal_Q_finite (hθ : ContDiff ℝ ∞ θ) (hk : HasCompactSupport θ)
    (hF : ContDiffOn ℝ ∞ F (Planar.strip s)) :
    Q s (fun z => θ z.2 • F z) < ⊤ := by
  have hm := (terminal_smooth A hθ hF).continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := ⊤) (terminal_compact A hk F)
  exact (ENNReal.pow_lt_top_iff.mp ((terminal_lower A θ hF.continuousOn).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hm.2))).resolve_right (by decide)

end Curvature.Optical.Bootstrap.WeakRay
