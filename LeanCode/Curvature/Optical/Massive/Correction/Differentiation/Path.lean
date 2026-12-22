import Curvature.Optical.Massive.Correction.Differentiation.Weak
import Curvature.Optical.Massive.Correction.Differentiation.Input
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Derivatives controlled by the input speed

For `st:a16-massive:correction`, the majorant consists of a
constant error plus the speed of the input. Bochner differentiation
of the resulting primitive gives a strong derivative almost everywhere.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions
noncomputable section

namespace Curvature.Optical.Massive.Correction.Differentiation

open Sharp (time time_open)
open Fourier.TimeSlices

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] {s K B : ℝ} {F f : ℝ → E} {p : ℝ → Y}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem weak_of_increment (hs : 0 < s) (hf : MemLp f 2 (time s))
    (hi : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, F b-F a = ∫ t in a..b, f t) :
    WeakTime 0 s F f := by
  rw [time_open] at hf
  have hh := hf.integrable (by norm_num)
  have hc := primitive_continuous hs.le hh
  have hv : Integrable (primitive 0 f) (length 0 s) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  intro φ
  have he : F =ᵐ[length 0 s] fun t => F 0 + primitive 0 f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact eq_add_of_sub_eq' (hi 0 (left_mem_Icc.mpr hs.le) t (Ioo_subset_Icc_self ht))
  refine (integral_congr_ae (he.mono fun t ht => congrArg (deriv φ t • ·) ht)).trans ?_
  simp only [smul_add]
  rw [integral_add (deriv_test_mul (integrable_const _) φ) (deriv_test_mul hv φ),
    primitive_weak hh φ,integral_smul_const,← interval_eq hs.le,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => φ.contDiff.differentiable (by simp) t)
      ((φ.contDiff.continuous_deriv (by simp)).intervalIntegrable _ _),
    image_eq_zero_of_notMem_tsupport (show s ∉ tsupport φ from
      fun ht => (lt_irrefl _) (φ.tsupport_subset ht).2),
    image_eq_zero_of_notMem_tsupport (show (0:ℝ) ∉ tsupport φ from
      fun ht => (lt_irrefl _) (φ.tsupport_subset ht).1),sub_zero,zero_smul,zero_add]

theorem strong (hs : 0 < s) (hf : MemLp f 2 (time s)) (hr : Represents 0 s F f F) :
    ∀ᵐ t ∂time s, HasDerivAt F (f t) t := by
  rw [time_open] at hf ⊢
  have h₀ : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr hs.le
  have hh := (interval_integrable (hf.integrable (by norm_num)) h₀
    (right_mem_Icc.mpr hs.le)).ae_hasDerivAt_integral
  rw [uIcc_of_le hs.le] at hh
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hh] with t ht hd
  refine ((hd (Ioo_subset_Icc_self ht) 0 h₀).const_add (F 0)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx using hr.formula hx

theorem controlled (hs : s ∈ Ioc 0 1) (hc : ContinuousOn F (Icc 0 s))
    (hp : MemLp p 2 (time s)) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hi : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, a ≤ b →
      ‖F b-F a‖ ≤ K * ((∫ t in a..b, ‖p t‖) + B*(b-a))) :
    ∃ z : ℝ → E, MemLp z 2 (time s) ∧ WeakTime 0 s F z ∧
      (∀ᵐ t ∂time s, HasDerivAt F (z t) t) ∧
      eLpNorm z 2 (time s) ≤ ENNReal.ofReal K * (eLpNorm p 2 (time s) + ENNReal.ofReal B) := by
  let l := fun t => K * (‖p t‖ + B)
  have hb : MemLp (fun _ : ℝ => B) 2 (time s) := memLp_const B
  have hm : MemLp l 2 (time s) := (hp.norm.add hb).const_mul K
  have hl : IntervalIntegrable (fun t => ‖p t‖) volume 0 s := by
    rw [time_open] at hp
    exact interval_integrable (hp.norm.integrable (by norm_num))
      (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le)
  have hd : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, a ≤ b → ‖F b-F a‖ ≤ ∫ t in a..b, l t := by
    intro a ha b hb' hab
    have hu := hl.mono_set (show uIcc a b ⊆ uIcc 0 s from by
      rw [uIcc_of_le hab,uIcc_of_le hs.1.le]; exact Icc_subset_Icc ha.1 hb'.2)
    rw [show (∫ t in a..b, l t) = _ from intervalIntegral.integral_const_mul K
      (fun t => ‖p t‖ + B),intervalIntegral.integral_add hu intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a)]
    exact hi a ha b hb' hab
  have hn : eLpNorm l 2 (time s) ≤ ENNReal.ofReal K * (eLpNorm p 2 (time s) + ENNReal.ofReal B) := by
    have he : time s univ ≤ 1 := by
      rw [time,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
      exact ENNReal.ofReal_le_one.mpr hs.2
    have h₀ : eLpNorm (fun _ : ℝ => B) 2 (time s) ≤ ENNReal.ofReal B := by
      rw [eLpNorm_const' _ (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num),← ofReal_norm,Real.norm_of_nonneg hB]
      exact mul_le_of_le_one_right' (ENNReal.rpow_le_one he (by positivity))
    have ha : eLpNorm (fun t => ‖p t‖+B) 2 (time s) ≤ eLpNorm p 2 (time s) + ENNReal.ofReal B :=
      (eLpNorm_add_le hp.1.norm hb.1 (by norm_num)).trans (add_le_add (eLpNorm_norm p).le h₀)
    have h₁ : ∀ᵐ t ∂time s, ‖l t‖ ≤ K*‖‖p t‖+B‖ := .of_forall fun t => by
      dsimp only [l]
      rw [norm_mul,Real.norm_of_nonneg hK]
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h₁ 2).trans (mul_le_mul_right ha _)
  rw [time_open] at hm
  obtain ⟨z,hz,hw,hr,hz'⟩ := differentiate hs.1 hc hm (fun _ _ => by unfold l; positivity) hd
  rw [← time_open] at hz hz'
  exact ⟨z,hz,hw,strong hs.1 hz hr,hz'.trans hn⟩

end Curvature.Optical.Massive.Correction.Differentiation
