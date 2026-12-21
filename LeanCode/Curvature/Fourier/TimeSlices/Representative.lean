import Curvature.Fourier.TimeSlices.Primitive

/-!
# Continuous time representatives from a weak derivative

Lemma 4.46 (`sc:fourier:time-representative`). Uniqueness is
asserted on the closed interval, without restricting off-domain
values. The increment formula is oriented, and its length estimate
allows equal endpoints.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open scoped Real
variable {a b s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g U : ℝ → E}

structure Represents (a b : ℝ) (f g U : ℝ → E) : Prop where
  continuous : ContinuousOn U (Icc a b)
  ae : U =ᵐ[length a b] f
  increment : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, U t - U s = ∫ r in s..t, g r

omit [CompleteSpace E] in
theorem primitive_continuous (hab : a ≤ b) (hg : Integrable g (length a b)) :
    ContinuousOn (primitive a g) (Icc a b) := by
  have hh : IntegrableOn g (uIcc a b) := by
    rw [uIcc_of_le hab,IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hg
  rw [← uIcc_of_le hab]
  exact intervalIntegral.continuousOn_primitive_interval hh

omit [CompleteSpace E] in
theorem Represents.unique {V : ℝ → E} (h : Represents a b f g U) (hab : a < b)
    (hv : ContinuousOn V (Icc a b)) (he : V =ᵐ[length a b] f) : EqOn U V (Icc a b) := by
  have hh : U =ᵐ[volume.restrict (Icc a b)] V := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact h.ae.trans he.symm
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne hh h.continuous hv

omit [CompleteSpace E] in
theorem Represents.formula (h : Represents a b f g U) (ht : t ∈ Icc a b) :
    U t = U a + ∫ r in a..t, g r :=
  eq_add_of_sub_eq' (h.increment a (left_mem_Icc.mpr (ht.1.trans ht.2)) t ht)

omit [CompleteSpace E] in
theorem Represents.norm_le (h : Represents a b f g U)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖U t - U s‖ ≤ ∫ r in s..t, ‖g r‖ := by
  rw [h.increment s hs t ht]
  exact intervalIntegral.norm_integral_le_integral_norm hst

omit [CompleteSpace E] in
theorem Represents.holder (h : Represents a b f g U) (hg : MemLp g 2 (length a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖U t - U s‖ ≤ √(t-s) * (eLpNorm g 2 (length s t)).toReal := by
  refine (h.norm_le hs ht hst).trans ?_
  rw [interval_eq hst]
  have hi : MemLp g 2 (length s t) :=
    hg.mono_measure (Measure.restrict_mono_set _ (Ioo_subset_Ioo hs.1 ht.2))
  have hh := finite_norm hi (C := univ) (measure_lt_top _ _)
  rw [setIntegral_univ,length,Measure.restrict_apply_univ,Real.volume_Ioo,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hst),← Real.sqrt_eq_rpow] at hh
  exact hh

theorem representative (hab : a < b) (hf : Integrable f (length a b))
    (hg : Integrable g (length a b)) (hw : WeakTime a b f g) :
    ∃ U, Represents a b f g U := by
  have hP := primitive_continuous hab.le hg
  have hi : Integrable (primitive a g) (length a b) :=
    (hP.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h₀ (φ : 𝓓(window a b,ℝ)) :
      (∫ t, deriv φ t • (f - primitive a g) t ∂length a b) = 0 := by
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (deriv_test_mul hf φ) (deriv_test_mul hi φ),hw φ,primitive_weak hg φ,sub_self]
  obtain ⟨c,hc⟩ := weak_constant hab (hf.sub hi) h₀
  refine ⟨fun t => c + primitive a g t,continuousOn_const.add hP,?_,?_⟩
  · filter_upwards [hc] with t ht
    exact (eq_add_of_sub_eq ht).symm
  · intro s hs t ht
    rw [add_sub_add_left_eq_sub,primitive,primitive]
    exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (interval_integrable hg (left_mem_Icc.mpr hab.le) hs)
      (interval_integrable hg hs ht)).symm

theorem representative_two (hab : a < b) (hf : MemLp f 2 (length a b))
    (hg : MemLp g 2 (length a b)) (hw : WeakTime a b f g) :
    ∃ U, Represents a b f g U ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖U t - U s‖ ≤ √(t-s) * (eLpNorm g 2 (length s t)).toReal := by
  obtain ⟨U,hU⟩ := representative hab (hf.integrable (by norm_num)) (hg.integrable (by norm_num)) hw
  exact ⟨U,hU,fun _ hs _ ht hst => hU.holder hg hs ht hst⟩

end Curvature.Fourier.TimeSlices
