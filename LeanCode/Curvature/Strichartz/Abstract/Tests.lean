import Curvature.Strichartz.Abstract.Setting

/-!
# Slices of the finite-range tests

Part (S7) of Definition `st:strichartz-abs-b:setting` and assertion (i) of Lemma
`st:strichartz-abs-b:adjoint`. A test is bounded by its supremum on a set of finite product
measure. The sections of this set are finite outside a null set of times, and Hölder's
inequality on the bounded window controls the norm of `L¹` in time with values in `L²`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Curvature.Strichartz.Abstract

variable {X : Type*} [MeasurableSpace X] {I : Set ℝ} {μ : I → Measure X} {ν : Measure (I × X)}
    {F : I × X → ℂ} {A : Set (I × X)} {J : Set ℝ}

/-- The section of a product set at one time. -/
def timeSection (A : Set (I × X)) (s : I) : Set X := {x | (s,x) ∈ A}

/-- The exceptional times `N_A`. -/
def infiniteSections (μ : I → Measure X) (A : Set (I × X)) : Set I :=
  {s | μ s (timeSection A s) = ⊤}

/-- The supremum of the absolute value, equal to zero on an empty domain. -/
def supValue (F : I × X → ℂ) : ℝ := ⨆ z, ‖F z‖

omit [MeasurableSpace X] in
theorem supValue_empty [IsEmpty (I × X)] (F : I × X → ℂ) : supValue F = 0 :=
  Real.iSup_of_isEmpty _

omit [MeasurableSpace X] in
theorem supValue_nonneg (F : I × X → ℂ) : 0 ≤ supValue F :=
  Real.iSup_nonneg fun _ => norm_nonneg _

namespace TestOn

variable (T : TestOn ν F A J)
include T

theorem le_supValue (z : I × X) : ‖F z‖ ≤ supValue F := by
  refine le_ciSup (f := fun z => ‖F z‖) ?_ z
  have h := (T.finite_range.image norm).bddAbove
  rwa [← range_comp] at h

theorem section_measurable (s : I) : MeasurableSet (timeSection A s) :=
  measurable_prodMk_left T.set_measurable

/-- The slices as simple functions. -/
def slice (s : I) : SimpleFunc X ℂ where
  toFun x := F (s,x)
  measurableSet_fiber' y := slice_measurable T.measurable s (measurableSet_singleton y)
  finite_range' := T.finite_range.subset (range_subset_iff.mpr fun x => mem_range_self (s,x))

theorem slice_coe (s : I) : ⇑(T.slice s) = fun x => F (s,x) := rfl

theorem slice_enorm_le (s : I) (x : X) : ‖F (s,x)‖ₑ ≤
    ‖(timeSection A s).indicator (fun _ => supValue F) x‖ₑ := by
  by_cases hx : x ∈ timeSection A s
  · rw [indicator_of_mem hx,← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((T.le_supValue _).trans (le_abs_self _))
  · rw [T.vanishes _ hx,enorm_zero]
    exact zero_le

theorem sliceNorm_le {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (s : I) : sliceNorm μ F p s ≤
    ENNReal.ofReal (supValue F) * μ s (timeSection A s) ^ (1/p.toReal) := by
  refine (eLpNorm_mono_enorm (T.slice_enorm_le s)).trans ?_
  rw [eLpNorm_indicator_const (T.section_measurable s) hp hp',← ofReal_norm,
    Real.norm_of_nonneg (supValue_nonneg F)]

/-- Slices over regular times have finite support and belong to every Lebesgue space. -/
theorem slice_finite {s : I} (hs : s ∉ infiniteSections μ A) :
    (T.slice s).FinMeasSupp (μ s) := by
  refine (measure_mono fun x hx => ?_).trans_lt (lt_top_iff_ne_top.mpr hs)
  by_contra h
  exact hx (T.vanishes _ h)

theorem slice_memLp {s : I} (hs : s ∉ infiniteSections μ A) (p : ℝ≥0∞) :
    MemLp (fun x => F (s,x)) p (μ s) := by
  have hm := (slice_measurable T.measurable s).aestronglyMeasurable (μ := μ s)
  by_cases h₀ : p = 0
  · rw [h₀]
    exact memLp_zero_iff_aestronglyMeasurable.mpr hm
  by_cases h₁ : p = ⊤
  · rw [h₁]
    exact memLp_top_of_bound hm (supValue F) (.of_forall fun x => T.le_supValue _)
  · exact (SimpleFunc.memLp_iff_finMeasSupp h₀ h₁).mpr (T.slice_finite hs)

theorem infiniteTimes_subset : infiniteTimes μ F ⊆ infiniteSections μ A := fun s hs => by
  by_contra h
  exact (T.slice_memLp h 2).eLpNorm_ne_top hs

theorem section_empty {s : I} (hs : s.val ∉ J) : timeSection A s = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hx => hs (T.over _ hx)

end TestOn

namespace Slices

variable (S : Slices I μ ν)
include S

theorem section_integral (hA : MeasurableSet A) :
    AEMeasurable (fun t => μ t (timeSection A t)) (timeMeasure I) ∧
      ∫⁻ t, μ t (timeSection A t) ∂timeMeasure I = ν A := by
  have hm : Measurable (A.indicator (1 : I × X → ℝ≥0∞)) := measurable_one.indicator hA
  have he (t : I) : ∫⁻ x, A.indicator (1 : I × X → ℝ≥0∞) (t,x) ∂μ t = μ t (timeSection A t) :=
    lintegral_indicator_one (measurable_prodMk_left hA)
  refine ⟨(S.measurable _ hm).congr (.of_forall he),?_⟩
  rw [← lintegral_indicator_one hA,S.tonelli _ hm]
  exact lintegral_congr fun t => (he t).symm

/-- The exceptional times of a set of finite measure are measurable and null. -/
theorem infiniteSections_null (hA : MeasurableSet A) (hf : ν A < ⊤) :
    NullMeasurableSet (infiniteSections μ A) (timeMeasure I) ∧
      timeMeasure I (infiniteSections μ A) = 0 := by
  obtain ⟨hm,hi⟩ := S.section_integral hA
  refine ⟨hm.nullMeasurableSet_preimage (measurableSet_singleton ⊤),?_⟩
  have h := ae_lt_top' hm (hi.trans_lt hf).ne
  simp only [ae_iff,not_lt,top_le_iff] at h
  exact h

theorem window_measure (hJ : Window I J) :
    timeMeasure I (Subtype.val ⁻¹' J) = volume J ∧ volume J < ⊤ := by
  refine ⟨?_,hJ.bounded.measure_lt_top⟩
  rw [timeMeasure_apply S.measurableSet,Subtype.image_preimage_coe,
    inter_eq_right.mpr hJ.subset]

/-- The bound of the norm of `L¹` in time with values in `L²`. -/
theorem timeSliceNorm_le (T : TestOn ν F A J) : timeSliceNorm μ F ≤
    volume J ^ (1/2 : ℝ) * ν A ^ (1/2 : ℝ) * ENNReal.ofReal (supValue F) := by
  obtain ⟨hm,hi⟩ := S.section_integral T.set_measurable
  have hJ : MeasurableSet (Subtype.val ⁻¹' J : Set I) :=
    measurable_subtype_coe T.window.connected.measurableSet
  let φ : I → ℝ≥0∞ := (Subtype.val ⁻¹' J : Set I).indicator 1
  have hφ : AEMeasurable φ (timeMeasure I) := (measurable_one.indicator hJ).aemeasurable
  have h₁ (s : I) : sliceNorm μ F 2 s ≤ ENNReal.ofReal (supValue F) *
      (φ * fun t => μ t (timeSection A t) ^ (1/2 : ℝ)) s := by
    refine (T.sliceNorm_le two_ne_zero ENNReal.ofNat_ne_top s).trans (mul_le_mul_right ?_ _)
    rw [ENNReal.toReal_ofNat,Pi.mul_apply]
    by_cases hs : s.val ∈ J
    · rw [show φ s = 1 from indicator_of_mem (s := Subtype.val ⁻¹' J) hs _,one_mul]
    · rw [T.section_empty hs,measure_empty,ENNReal.zero_rpow_of_pos (by norm_num)]
      exact zero_le
  have h₂ := ENNReal.lintegral_mul_le_Lp_mul_Lq (timeMeasure I) Real.HolderConjugate.two_two hφ
    (hm.pow_const (1/2 : ℝ))
  have h₃ : ∫⁻ s, φ s ^ (2:ℝ) ∂timeMeasure I = volume J := by
    rw [← (S.window_measure T.window).1,← lintegral_indicator_one hJ]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ (Subtype.val ⁻¹' J : Set I)
    · simp only [φ,indicator_of_mem hs,Pi.one_apply,ENNReal.one_rpow]
    · simp only [φ,indicator_of_notMem hs]
      exact ENNReal.zero_rpow_of_pos two_pos
  have h₄ : ∫⁻ s, (μ s (timeSection A s) ^ (1/2 : ℝ)) ^ (2:ℝ) ∂timeMeasure I = ν A := by
    rw [← hi]
    refine lintegral_congr fun s => ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [h₃,h₄] at h₂
  refine (lintegral_mono h₁).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_comm]
  exact mul_le_mul_left h₂ _

theorem timeSliceNorm_lt_top (T : TestOn ν F A J) : timeSliceNorm μ F < ⊤ := by
  refine (S.timeSliceNorm_le T).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_)
    ENNReal.ofReal_lt_top)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (S.window_measure T.window).2.ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) T.set_finite.ne

/-- The powers of the slice norms are the slice integrals of the powers. -/
theorem sliceNorm_integral {p : ℝ} (hp : 1 ≤ p) (hF : Measurable F) :
    ∫⁻ s, sliceNorm μ F (ENNReal.ofReal p) s ^ p ∂timeMeasure I =
      eLpNorm F (ENNReal.ofReal p) ν ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have h (a : ℝ≥0∞) : (a ^ (1/p)) ^ p = a := by
    rw [← ENNReal.rpow_mul,one_div_mul_cancel hp₀.ne',ENNReal.rpow_one]
  rw [finite_norm hp₀,h,S.tonelli _ (hF.enorm.pow_const p)]
  exact lintegral_congr fun s => by rw [sliceNorm_eq hp,h]

/-- The slice norms of a test are measurable with integrable powers, and the exceptional times
are measurable and null. -/
theorem test_slices (T : Test ν F) :
    (∀ p : ℝ, 1 ≤ p → AEMeasurable (sliceNorm μ F (ENNReal.ofReal p)) (timeMeasure I) ∧
      ∫⁻ s, sliceNorm μ F (ENNReal.ofReal p) s ^ p ∂timeMeasure I < ⊤) ∧
      NullMeasurableSet (infiniteTimes μ F) (timeMeasure I) ∧
      timeMeasure I (infiniteTimes μ F) = 0 := by
  obtain ⟨A,J,T⟩ := T
  refine ⟨fun p hp => ⟨S.sliceNorm_aemeasurable hp T.measurable,?_⟩,
    S.infiniteTimes_measurable T.measurable,measure_mono_null T.infiniteTimes_subset
      (S.infiniteSections_null T.set_measurable T.set_finite).2⟩
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  rw [S.sliceNorm_integral hp T.measurable,finite_norm hp₀,← ENNReal.rpow_mul,
    one_div_mul_cancel hp₀.ne',ENNReal.rpow_one]
  have hb (z : I × X) : ‖F z‖ₑ ^ p ≤
      A.indicator (fun _ => ENNReal.ofReal (supValue F) ^ p) z := by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz,← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (T.le_supValue z)) hp₀.le
    · rw [T.vanishes z hz,enorm_zero,ENNReal.zero_rpow_of_pos hp₀]
      exact zero_le
  refine (lintegral_mono hb).trans_lt ?_
  rw [lintegral_indicator_const T.set_measurable]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp₀.le ENNReal.ofReal_ne_top)
    T.set_finite

/-- Assertion (i) of the adjoint estimate. -/
theorem adjoint_slices (T : TestOn ν F A J) :
    infiniteTimes μ F ⊆ infiniteSections μ A ∧
      NullMeasurableSet (infiniteSections μ A) (timeMeasure I) ∧
      timeMeasure I (infiniteSections μ A) = 0 ∧
      (∀ s ∉ infiniteSections μ A, MemLp (fun x => F (s,x)) 1 (μ s) ∧
        MemLp (fun x => F (s,x)) 2 (μ s) ∧ MemLp (fun x => F (s,x)) ⊤ (μ s)) ∧
      timeSliceNorm μ F ≤
        volume J ^ (1/2 : ℝ) * ν A ^ (1/2 : ℝ) * ENNReal.ofReal (supValue F) ∧
      volume J ^ (1/2 : ℝ) * ν A ^ (1/2 : ℝ) * ENNReal.ofReal (supValue F) < ⊤ := by
  obtain ⟨hm,h₀⟩ := S.infiniteSections_null T.set_measurable T.set_finite
  refine ⟨T.infiniteTimes_subset,hm,h₀,
    fun s hs => ⟨T.slice_memLp hs 1,T.slice_memLp hs 2,T.slice_memLp hs ⊤⟩,
    S.timeSliceNorm_le T,ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) ENNReal.ofReal_lt_top⟩
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (S.window_measure T.window).2.ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) T.set_finite.ne

end Slices

end Curvature.Strichartz.Abstract
