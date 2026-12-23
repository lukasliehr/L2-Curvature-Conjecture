import Curvature.Strichartz.Background
import Curvature.Strichartz.Maximal.Conventions
import Curvature.Strichartz.Time

/-!
# Setting of the `TT*` argument

Definition `st:strichartz-abs-b:setting`. The time interval is a subset of the line with
Lebesgue measure on the subtype, so an empty interval and a singleton are included. The slice
measures and the product measure are related only by the extended Tonelli identity. The identity
for integrable complex functions, the null time levels and the measurability of the slice norms
are consequences. The inner products are linear in the first slot.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace Curvature.Strichartz.Abstract

open Sobolev (pairing)

variable {X : Type*} [MeasurableSpace X] {I : Set ℝ} {μ : I → Measure X} {ν : Measure (I × X)}

/-- Lebesgue measure on a set of times, as a measure on the subtype. -/
def timeMeasure (I : Set ℝ) : Measure I := volume.comap Subtype.val

/-- Parts (S1)–(S3): an interval, sigma-finite slice measures and their product measure. The
slice integrals are measurable for the completion of time, and Tonelli's identity holds. -/
structure Slices (I : Set ℝ) (μ : I → Measure X) (ν : Measure (I × X)) : Prop where
  interval : I.OrdConnected
  sigmaFinite : ∀ t, SigmaFinite (μ t)
  measurable : ∀ G : I × X → ℝ≥0∞, Measurable G →
    AEMeasurable (fun t => ∫⁻ x, G (t,x) ∂μ t) (timeMeasure I)
  tonelli : ∀ G : I × X → ℝ≥0∞, Measurable G →
    ∫⁻ z, G z ∂ν = ∫⁻ t, ∫⁻ x, G (t,x) ∂μ t ∂timeMeasure I

/-- A bounded subinterval of the time interval. -/
structure Window (I J : Set ℝ) : Prop where
  connected : J.OrdConnected
  subset : J ⊆ I
  bounded : Bornology.IsBounded J

/-- Part (S4): an exhaustion by sets of finite measure over bounded windows. -/
def Exhausted (ν : Measure (I × X)) : Prop :=
  ∃ (Ω : ℕ → Set (I × X)) (J : ℕ → Set ℝ), Monotone Ω ∧ (∀ R, MeasurableSet (Ω R)) ∧
    (∀ R, Window I (J R)) ∧ (∀ R, ∀ z ∈ Ω R, z.1.val ∈ J R) ∧ (∀ R, ν (Ω R) < ⊤) ∧
      ⋃ R, Ω R = univ

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A jointly measurable function represents every time value of `U h`. -/
def Realizes (U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)) (h : H) (v : I × X → ℂ) : Prop :=
  Measurable v ∧ ∀ t, (fun x => v (t,x)) =ᵐ[μ t] U t h

/-- Parts (S1)–(S3), (S5) and (S6). -/
structure Setting (I : Set ℝ) (μ : I → Measure X) (ν : Measure (I × X))
    (U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)) : Prop extends Slices I μ ν where
  joint : ∀ h, ∃ v, Realizes U h v

/-- Part (TI): the uniform energy bound and the dispersive bound of the composition. -/
structure TwoInputs [CompleteSpace H] (U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)) (E D : ℝ) : Prop where
  energy_nonneg : 0 ≤ E
  dispersion_nonneg : 0 ≤ D
  energy : ∀ t h, ‖U t h‖ ≤ E * ‖h‖
  dispersion : ∀ t s : I, s ≠ t → ∀ f : Lp ℂ 2 (μ s), MemLp f 1 (μ s) →
    MemLp (U t (ContinuousLinearMap.adjoint (U s) f)) ⊤ (μ t) ∧
      eLpNorm (U t (ContinuousLinearMap.adjoint (U s) f)) ⊤ (μ t) ≤
        ENNReal.ofReal (D * |t.val-s.val|⁻¹) * eLpNorm f 1 (μ s)

/-- The slice inner products and the defining property of the adjoints in (S2) and (S5). -/
theorem slice_adjoint [CompleteSpace H] (U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)) (t : I) (h : H)
    (f : Lp ℂ 2 (μ t)) :
    pairing ℂ (U t h) f = ∫ x, U t h x * conj (f x) ∂μ t ∧
      pairing ℂ (U t h) f = pairing ℂ h (ContinuousLinearMap.adjoint (U t) f) := by
  refine ⟨((L2_pairing ℂ (U t h) f).2.2).trans (integral_congr_ae (.of_forall fun x => ?_)),
    (adjoint (U t)).2 h f⟩
  exact RCLike.inner_apply _ _

end Operators

/-- Part (S7): a finite-range function which vanishes outside the set `A` of finite measure
over the bounded window `J`. -/
structure TestOn (ν : Measure (I × X)) (F : I × X → ℂ) (A : Set (I × X)) (J : Set ℝ) : Prop where
  measurable : Measurable F
  finite_range : (range F).Finite
  set_measurable : MeasurableSet A
  set_finite : ν A < ⊤
  window : Window I J
  over : ∀ z ∈ A, z.1.val ∈ J
  vanishes : ∀ z ∉ A, F z = 0

/-- The test class of (S7). -/
def Test (ν : Measure (I × X)) (F : I × X → ℂ) : Prop := ∃ A J, TestOn ν F A J

/-- The extended slice norm `b_{F,p}`. -/
def sliceNorm (μ : I → Measure X) (F : I × X → ℂ) (p : ℝ≥0∞) (s : I) : ℝ≥0∞ :=
  eLpNorm (fun x => F (s,x)) p (μ s)

/-- The exceptional times `N_F`. -/
def infiniteTimes (μ : I → Measure X) (F : I × X → ℂ) : Set I := {s | sliceNorm μ F 2 s = ⊤}

/-- The norm of `L¹` in time with values in `L²`. -/
def timeSliceNorm (μ : I → Measure X) (F : I × X → ℂ) : ℝ≥0∞ :=
  ∫⁻ s, sliceNorm μ F 2 s ∂timeMeasure I

open scoped Classical in
/-- The slice class in `L²`, equal to zero at exceptional times. -/
def sliceClass (μ : I → Measure X) (F : I × X → ℂ) (s : I) : Lp ℂ 2 (μ s) :=
  if h : MemLp (fun x => F (s,x)) 2 (μ s) then h.toLp _ else 0

theorem sliceNorm_eq {p : ℝ} (hp : 1 ≤ p) (F : I × X → ℂ) (s : I) :
    sliceNorm μ F (ENNReal.ofReal p) s = (∫⁻ x, ‖F (s,x)‖ₑ ^ p ∂μ s) ^ (1/p) :=
  finite_norm (zero_lt_one.trans_le hp) _

theorem slice_measurable {F : I × X → ℂ} (hF : Measurable F) (s : I) :
    Measurable fun x => F (s,x) :=
  hF.comp measurable_prodMk_left

theorem sliceClass_coe {F : I × X → ℂ} (hF : Measurable F) {s : I}
    (hs : s ∉ infiniteTimes μ F) : (sliceClass μ F s : X → ℂ) =ᵐ[μ s] fun x => F (s,x) := by
  have h : MemLp (fun x => F (s,x)) 2 (μ s) :=
    ⟨(slice_measurable hF s).aestronglyMeasurable,lt_top_iff_ne_top.mpr hs⟩
  rw [sliceClass,dif_pos h]
  exact h.coeFn_toLp

section Time

variable (hI : MeasurableSet I)
include hI

theorem timeMeasure_apply (B : Set I) : timeMeasure I B = volume (Subtype.val '' B) :=
  (MeasurableEmbedding.subtype_coe hI).comap_apply volume B

theorem timeMeasure_singleton (a : I) : timeMeasure I {a} = 0 := by
  rw [timeMeasure_apply hI,image_singleton,Real.volume_singleton]

theorem time_lintegral (f : ℝ → ℝ≥0∞) : ∫⁻ t, f t ∂timeMeasure I = ∫⁻ t in I, f t :=
  lintegral_subtype_comap hI f

end Time

/-- The constant of the time convolution estimate is the square of the constant `c_*`. -/
def strichartzConstant : ℝ := timeCost ^ (1/2 : ℝ)

theorem strichartzConstant_pos : 0 < strichartzConstant := Real.rpow_pos_of_pos timeCost_pos _

theorem strichartzConstant_sq : strichartzConstant ^ 2 = timeCost := by
  rw [strichartzConstant,← Real.sqrt_eq_rpow,Real.sq_sqrt timeCost_pos.le]

namespace Slices

variable (S : Slices I μ ν)
include S

theorem measurableSet : MeasurableSet I := S.interval.measurableSet

/-- The slice norms are measurable in time, with infinite values allowed. -/
theorem sliceNorm_aemeasurable {p : ℝ} (hp : 1 ≤ p) {F : I × X → ℂ} (hF : Measurable F) :
    AEMeasurable (sliceNorm μ F (ENNReal.ofReal p)) (timeMeasure I) := by
  have h := (S.measurable (fun z => ‖F z‖ₑ ^ p) (hF.enorm.pow_const p)).pow_const (1/p)
  exact h.congr (.of_forall fun s => (sliceNorm_eq hp F s).symm)

theorem sliceNorm_two {F : I × X → ℂ} (hF : Measurable F) :
    AEMeasurable (sliceNorm μ F 2) (timeMeasure I) := by
  have h := S.sliceNorm_aemeasurable one_le_two hF
  rwa [ENNReal.ofReal_ofNat] at h

theorem infiniteTimes_measurable {F : I × X → ℂ} (hF : Measurable F) :
    NullMeasurableSet (infiniteTimes μ F) (timeMeasure I) :=
  (S.sliceNorm_two hF).nullMeasurableSet_preimage (measurableSet_singleton ⊤)

/-- Each time level is null, also when its slice has infinite measure. -/
theorem level_null (a : I) : ν {z | z.1 = a} = 0 := by
  have hm : MeasurableSet {z : I × X | z.1 = a} := measurable_fst (measurableSet_singleton a)
  rw [← lintegral_indicator_one hm,S.tonelli _ (measurable_one.indicator hm)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have ha : ∀ᵐ t ∂timeMeasure I, t ≠ a := by
    rw [ae_iff]
    simpa using timeMeasure_singleton S.measurableSet a
  filter_upwards [ha] with t ht
  refine (lintegral_congr fun x => ?_).trans lintegral_zero
  exact indicator_of_notMem (s := {z : I × X | z.1 = a}) ht _

/-- Tonelli's identity for the absolute value of an integrable function. -/
theorem absolute {G : I × X → ℂ} (hG : Measurable G) (hi : Integrable G ν) :
    AEMeasurable (fun t => ∫⁻ x, ‖G (t,x)‖ₑ ∂μ t) (timeMeasure I) ∧
      (∫⁻ t, ∫⁻ x, ‖G (t,x)‖ₑ ∂μ t ∂timeMeasure I) < ⊤ ∧
      NullMeasurableSet {t | ∫⁻ x, ‖G (t,x)‖ₑ ∂μ t = ⊤} (timeMeasure I) ∧
      (∀ᵐ t ∂timeMeasure I, ∫⁻ x, ‖G (t,x)‖ₑ ∂μ t < ⊤) ∧
      ∀ᵐ t ∂timeMeasure I, Integrable (fun x => G (t,x)) (μ t) := by
  have hm := S.measurable _ hG.enorm
  have hf : (∫⁻ t, ∫⁻ x, ‖G (t,x)‖ₑ ∂μ t ∂timeMeasure I) < ⊤ := by
    rw [← S.tonelli _ hG.enorm]
    exact hi.2
  have ha := ae_lt_top' hm hf.ne
  refine ⟨hm,hf,hm.nullMeasurableSet_preimage (measurableSet_singleton ⊤),ha,?_⟩
  filter_upwards [ha] with t ht
  exact ⟨(slice_measurable hG t).aestronglyMeasurable,ht⟩

theorem integral_real {g : I × X → ℝ} (hg : Measurable g) (hi : Integrable g ν) :
    Integrable (fun t => ∫ x, g (t,x) ∂μ t) (timeMeasure I) ∧
      ∫ z, g z ∂ν = ∫ t, ∫ x, g (t,x) ∂μ t ∂timeMeasure I := by
  have hp := S.measurable _ hg.ennreal_ofReal
  have hn := S.measurable _ hg.neg.ennreal_ofReal
  have hp' : (∫⁻ t, ∫⁻ x, ENNReal.ofReal (g (t,x)) ∂μ t ∂timeMeasure I) ≠ ⊤ := by
    rw [← S.tonelli _ hg.ennreal_ofReal]
    exact (Integrable.lintegral_lt_top hi).ne
  have hn' : (∫⁻ t, ∫⁻ x, ENNReal.ofReal ((-g) (t,x)) ∂μ t ∂timeMeasure I) ≠ ⊤ := by
    rw [← S.tonelli _ hg.neg.ennreal_ofReal]
    exact (Integrable.lintegral_lt_top hi.neg).ne
  have ha : ∀ᵐ t ∂timeMeasure I, Integrable (fun x => g (t,x)) (μ t) := by
    have hm := S.measurable _ hg.enorm
    have hf : (∫⁻ t, ∫⁻ x, ‖g (t,x)‖ₑ ∂μ t ∂timeMeasure I) ≠ ⊤ := by
      rw [← S.tonelli _ hg.enorm]
      exact hi.2.ne
    filter_upwards [ae_lt_top' hm hf] with t ht
    exact ⟨(hg.comp measurable_prodMk_left).aestronglyMeasurable,ht⟩
  have he : (fun t => ∫ x, g (t,x) ∂μ t) =ᵐ[timeMeasure I] fun t =>
      (∫⁻ x, ENNReal.ofReal (g (t,x)) ∂μ t).toReal -
        (∫⁻ x, ENNReal.ofReal ((-g) (t,x)) ∂μ t).toReal := by
    filter_upwards [ha] with t ht
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ht
  have h₁ := integrable_toReal_of_lintegral_ne_top hp hp'
  have h₂ := integrable_toReal_of_lintegral_ne_top hn hn'
  refine ⟨(h₁.sub h₂).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub h₁ h₂,integral_toReal hp (ae_lt_top' hp hp'),
    integral_toReal hn (ae_lt_top' hn hn'),← S.tonelli _ hg.ennreal_ofReal,
    ← S.tonelli _ hg.neg.ennreal_ofReal]
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi

/-- The iterated identity for integrable complex functions. The inner integral is zero where
the slice is not integrable. -/
theorem integral {G : I × X → ℂ} (hG : Measurable G) (hi : Integrable G ν) :
    Integrable (fun t => ∫ x, G (t,x) ∂μ t) (timeMeasure I) ∧
      ∫ z, G z ∂ν = ∫ t, ∫ x, G (t,x) ∂μ t ∂timeMeasure I := by
  obtain ⟨hr,hr'⟩ := S.integral_real (Complex.measurable_re.comp hG) hi.re
  obtain ⟨hm,hm'⟩ := S.integral_real (Complex.measurable_im.comp hG) hi.im
  have he : (fun t => ∫ x, G (t,x) ∂μ t) =ᵐ[timeMeasure I] fun t =>
      ((∫ x, (G (t,x)).re ∂μ t : ℝ) : ℂ) + ((∫ x, (G (t,x)).im ∂μ t : ℝ) : ℂ) * Complex.I := by
    filter_upwards [(S.absolute hG hi).2.2.2.2] with t ht
    exact (integral_re_add_im ht).symm
  have hr₁ : Integrable (fun t => ((∫ x, (G (t,x)).re ∂μ t : ℝ) : ℂ)) (timeMeasure I) :=
    hr.ofReal
  have hm₁ : Integrable (fun t => ((∫ x, (G (t,x)).im ∂μ t : ℝ) : ℂ) * Complex.I)
      (timeMeasure I) := hm.ofReal.mul_const _
  refine ⟨(hr₁.add hm₁).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add hr₁ hm₁,integral_mul_const,integral_complex_ofReal,
    integral_complex_ofReal]
  refine (integral_re_add_im hi).symm.trans ?_
  exact congrArg₂ (fun a b : ℝ => (a : ℂ) + (b : ℂ) * Complex.I) hr' hm'

end Slices

end Curvature.Strichartz.Abstract
