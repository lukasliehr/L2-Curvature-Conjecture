import Curvature.Strichartz.Abstract.Tests

/-!
# The adjoint of a test

Assertion (ii) of Lemma `st:strichartz-abs-b:adjoint`. The slice adjoints give scalar
integrands whose time integral represents the pairing with every joint realization. This linear
functional is bounded by the norm of `L¹` in time with values in `L²`, and the Riesz theorem
gives the vector `T^*F`. Its square is obtained by testing the representation with the slice
vectors themselves, so that only scalar functions of one time are integrated.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Curvature.Strichartz.Abstract

open Sobolev (pairing)

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {I : Set ℝ} {μ : I → Measure X} {ν : Measure (I × X)}
    {U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)} {F : I × X → ℂ} {A : Set (I × X)} {J : Set ℝ} {E : ℝ}

/-- The defining property of the vector `T^*F`, for every choice of the joint realization. -/
def Represents (U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)) (ν : Measure (I × X)) (F : I × X → ℂ)
    (w : H) : Prop :=
  ∀ h v, Realizes U h v → Integrable (fun z => v z * conj (F z)) ν ∧
    pairing ℂ h w = ∫ z, v z * conj (F z) ∂ν

theorem pairing_conj (h k : H) : conj (pairing ℂ h k) = pairing ℂ k h :=
  inner_conj_symm _ _

theorem pairing_ext {w w' : H} (h : ∀ k : H, pairing ℂ k w = pairing ℂ k w') : w = w' :=
  ext_inner_right ℂ h

/-- The absolute slice pairing is controlled by the energy bound at every time. -/
theorem slice_absolute (hE : ∀ t h, ‖U t h‖ ≤ E * ‖h‖) (hF : Measurable F) {h : H}
    {v : I × X → ℂ} (hv : Realizes U h v) (s : I) :
    ∫⁻ x, ‖v (s,x) * conj (F (s,x))‖ₑ ∂μ s ≤ ENNReal.ofReal (E * ‖h‖) * sliceNorm μ F 2 s := by
  have hm := (slice_measurable hv.1 s).aestronglyMeasurable (μ := μ s)
  have hm' : AEStronglyMeasurable (fun x => conj (F (s,x))) (μ s) :=
    (Complex.continuous_conj.measurable.comp (slice_measurable hF s)).aestronglyMeasurable
  have h₁ : eLpNorm ((fun x => v (s,x)) • fun x => conj (F (s,x))) 1 (μ s) ≤
      eLpNorm (fun x => v (s,x)) 2 (μ s) * eLpNorm (fun x => conj (F (s,x))) 2 (μ s) :=
    eLpNorm_smul_le_mul_eLpNorm (𝕜 := ℂ) (E := ℂ) hm' hm
  rw [eLpNorm_one_eq_lintegral_enorm] at h₁
  refine h₁.trans (mul_le_mul' ?_ (le_of_eq ?_))
  · rw [eLpNorm_congr_ae (hv.2 s),← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hE s h)
  · exact eLpNorm_congr_norm_ae (.of_forall fun x => RCLike.norm_conj _)

theorem test_integrable (S : Slices I μ ν) (T : TestOn ν F A J)
    (hE : ∀ t h, ‖U t h‖ ≤ E * ‖h‖) {h : H} {v : I × X → ℂ} (hv : Realizes U h v) :
    Measurable (fun z => v z * conj (F z)) ∧ Integrable (fun z => v z * conj (F z)) ν ∧
      ∫⁻ z, ‖v z * conj (F z)‖ₑ ∂ν ≤ ENNReal.ofReal (E * ‖h‖) * timeSliceNorm μ F := by
  have hm : Measurable (fun z => v z * conj (F z)) :=
    hv.1.mul (Complex.continuous_conj.measurable.comp T.measurable)
  have hb : ∫⁻ z, ‖v z * conj (F z)‖ₑ ∂ν ≤
      ENNReal.ofReal (E * ‖h‖) * timeSliceNorm μ F := by
    rw [S.tonelli _ hm.enorm]
    refine (lintegral_mono fun s => slice_absolute hE T.measurable hv s).trans_eq ?_
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  exact ⟨hm,⟨hm.aestronglyMeasurable,hb.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (S.timeSliceNorm_lt_top T))⟩,hb⟩

variable [CompleteSpace H]

/-- The slice vectors `U(s)^*[F_s]`. -/
def sliceVector (U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)) (F : I × X → ℂ) (s : I) : H :=
  ContinuousLinearMap.adjoint (U s) (sliceClass μ F s)

/-- The pairing of two slice vectors is the kernel of the composition `U(t)U(s)^*`. -/
theorem sliceVector_pairing (F : I × X → ℂ) (s t : I) :
    pairing ℂ (sliceVector U F s) (sliceVector U F t) =
      pairing ℂ (U t (ContinuousLinearMap.adjoint (U s) (sliceClass μ F s)))
        (sliceClass μ F t) :=
  ((slice_adjoint U t (sliceVector U F s) (sliceClass μ F t)).2).symm

theorem slice_pairing (hF : Measurable F) {h : H} {v : I × X → ℂ} (hv : Realizes U h v) {s : I}
    (hs : s ∉ infiniteTimes μ F) :
    ∫ x, v (s,x) * conj (F (s,x)) ∂μ s = pairing ℂ h (sliceVector U F s) := by
  obtain ⟨h₁,h₂⟩ := slice_adjoint U s h (sliceClass μ F s)
  rw [sliceVector,← h₂,h₁]
  refine integral_congr_ae ?_
  filter_upwards [hv.2 s,sliceClass_coe hF hs] with x h₃ h₄
  rw [h₃,h₄]

/-- The pairing with a realization is the time integral of the scalar slice pairings. -/
theorem scalar_representation (S : Slices I μ ν) (T : TestOn ν F A J)
    (hE : ∀ t h, ‖U t h‖ ≤ E * ‖h‖) {h : H} {v : I × X → ℂ} (hv : Realizes U h v) :
    Integrable (fun s => pairing ℂ h (sliceVector U F s)) (timeMeasure I) ∧
      ∫ z, v z * conj (F z) ∂ν = ∫ s, pairing ℂ h (sliceVector U F s) ∂timeMeasure I := by
  obtain ⟨hm,hi,-⟩ := test_integrable S T hE hv
  obtain ⟨h₁,h₂⟩ := S.integral hm hi
  have he : (fun s => ∫ x, v (s,x) * conj (F (s,x)) ∂μ s) =ᵐ[timeMeasure I]
      fun s => pairing ℂ h (sliceVector U F s) := by
    have hn : ∀ᵐ s ∂timeMeasure I, s ∉ infiniteTimes μ F :=
      measure_eq_zero_iff_ae_notMem.mp (S.test_slices ⟨A,J,T⟩).2.2
    exact hn.mono fun s hs => slice_pairing T.measurable hv hs
  exact ⟨h₁.congr he,h₂.trans (integral_congr_ae he)⟩

/-- The scalar functional bounded by the energy and by the norm of the test. -/
theorem scalar_bound (S : Slices I μ ν) (T : TestOn ν F A J) (h₀ : 0 ≤ E)
    (hE : ∀ t h, ‖U t h‖ ≤ E * ‖h‖) {h : H} {v : I × X → ℂ} (hv : Realizes U h v) :
    ‖∫ s, pairing ℂ h (sliceVector U F s) ∂timeMeasure I‖ ≤
      E * (timeSliceNorm μ F).toReal * ‖h‖ := by
  rw [← (scalar_representation S T hE hv).2]
  have h₁ := (enorm_integral_le_lintegral_enorm _).trans (test_integrable S T hE hv).2.2
  rw [← ofReal_norm,← ENNReal.ofReal_toReal (S.timeSliceNorm_lt_top T).ne,
    ← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₁
  linarith

/-- Existence and uniqueness of the vector `T^*F`. -/
theorem adjoint_exists (S : Setting I μ ν U) (T : TestOn ν F A J) (h₀ : 0 ≤ E)
    (hE : ∀ t h, ‖U t h‖ ≤ E * ‖h‖) : ∃! w : H, Represents U ν F w := by
  have hi (h : H) : Integrable (fun s => pairing ℂ h (sliceVector U F s)) (timeMeasure I) := by
    obtain ⟨v,hv⟩ := S.joint h
    exact (scalar_representation S.toSlices T hE hv).1
  let ℓ : H →ₗ[ℂ] ℂ :=
    { toFun h := ∫ s, pairing ℂ h (sliceVector U F s) ∂timeMeasure I
      map_add' h k := by
        rw [← integral_add (hi h) (hi k)]
        exact integral_congr_ae (.of_forall fun s => inner_add_right _ _ _)
      map_smul' c h := by
        rw [RingHom.id_apply,smul_eq_mul,← integral_const_mul]
        exact integral_congr_ae (.of_forall fun s => Sobolev.pairing_smul _ _ _) }
  have hb (h : H) : ‖ℓ h‖ ≤ E * (timeSliceNorm μ F).toReal * ‖h‖ := by
    obtain ⟨v,hv⟩ := S.joint h
    exact scalar_bound S.toSlices T h₀ hE hv
  obtain ⟨w,⟨-,hw⟩,-⟩ := riesz (ℓ.mkContinuous _ hb)
  refine ⟨w,fun h v hv => ⟨(test_integrable S.toSlices T hE hv).2.1,?_⟩,fun w' hw' => ?_⟩
  · rw [(scalar_representation S.toSlices T hE hv).2]
    exact (hw h).symm
  · refine pairing_ext fun h => ?_
    obtain ⟨v,hv⟩ := S.joint h
    rw [(hw' h v hv).2,(scalar_representation S.toSlices T hE hv).2]
    exact hw h

open scoped Classical in
/-- The scalar integrand of the square identity, zero at the exceptional times. -/
def squareIntegrand (U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)) (F : I × X → ℂ) (A : Set (I × X))
    (t s : I) : ℂ :=
  if t ∈ infiniteSections μ A ∨ s ∈ infiniteSections μ A then 0 else
    pairing ℂ (U t (ContinuousLinearMap.adjoint (U s) (sliceClass μ F s))) (sliceClass μ F t)

/-- The iterated square identity, with integrable inner and outer scalar functions. -/
theorem square_identity (S : Setting I μ ν U) (T : TestOn ν F A J)
    (hE : ∀ t h, ‖U t h‖ ≤ E * ‖h‖) {w : H} (hw : Represents U ν F w) :
    (∀ t, Integrable (squareIntegrand U F A t) (timeMeasure I)) ∧
      Integrable (fun t => ∫ s, squareIntegrand U F A t s ∂timeMeasure I) (timeMeasure I) ∧
      ((‖w‖ ^ 2 : ℝ) : ℂ) =
        ∫ t, ∫ s, squareIntegrand U F A t s ∂timeMeasure I ∂timeMeasure I := by
  have hr (h : H) : Integrable (fun s => pairing ℂ h (sliceVector U F s)) (timeMeasure I) ∧
      pairing ℂ h w = ∫ s, pairing ℂ h (sliceVector U F s) ∂timeMeasure I := by
    obtain ⟨v,hv⟩ := S.joint h
    obtain ⟨h₁,h₂⟩ := scalar_representation S.toSlices T hE hv
    exact ⟨h₁,(hw h v hv).2.trans h₂⟩
  have hn : ∀ᵐ s ∂timeMeasure I, s ∉ infiniteSections μ A := measure_eq_zero_iff_ae_notMem.mp
    (S.infiniteSections_null T.set_measurable T.set_finite).2
  have hc (t : I) : Integrable (fun s => pairing ℂ (sliceVector U F s) (sliceVector U F t))
      (timeMeasure I) ∧ pairing ℂ w (sliceVector U F t) =
        ∫ s, pairing ℂ (sliceVector U F s) (sliceVector U F t) ∂timeMeasure I := by
    obtain ⟨h₁,h₂⟩ := hr (sliceVector U F t)
    have he (s : I) : conj (pairing ℂ (sliceVector U F t) (sliceVector U F s)) =
        pairing ℂ (sliceVector U F s) (sliceVector U F t) := pairing_conj _ _
    refine ⟨(Complex.conjCLE.toContinuousLinearMap.integrable_comp h₁).congr (.of_forall he),?_⟩
    rw [← pairing_conj,h₂,← integral_conj]
    exact integral_congr_ae (.of_forall he)
  have hq (t : I) (ht : t ∉ infiniteSections μ A) : squareIntegrand U F A t =ᵐ[timeMeasure I]
      fun s => pairing ℂ (sliceVector U F s) (sliceVector U F t) := by
    filter_upwards [hn] with s hs
    rw [squareIntegrand,if_neg (not_or.mpr ⟨ht,hs⟩),sliceVector_pairing]
  have hz (t : I) (ht : t ∈ infiniteSections μ A) : squareIntegrand U F A t = 0 :=
    funext fun s => if_pos (.inl ht)
  have ho : (fun t => ∫ s, squareIntegrand U F A t s ∂timeMeasure I) =ᵐ[timeMeasure I]
      fun t => pairing ℂ w (sliceVector U F t) := by
    filter_upwards [hn] with t ht
    rw [integral_congr_ae (hq t ht),(hc t).2]
  refine ⟨fun t => ?_,(hr w).1.congr ho.symm,?_⟩
  · by_cases ht : t ∈ infiniteSections μ A
    · rw [hz t ht]
      exact integrable_zero _ _ _
    · exact (hc t).1.congr (hq t ht).symm
  · rw [integral_congr_ae ho,← (hr w).2]
    refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
    push_cast
    rfl

end Curvature.Strichartz.Abstract
