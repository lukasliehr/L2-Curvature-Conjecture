import Curvature.ProductSlab.Atoms.Budget
import Curvature.ProductSlab.Atoms.NullForm
import Curvature.ProductSlab.Atoms.NullForm.Frame

/-!
# Simultaneous compact tests for a smooth null form

Lemma `st:fd163-1:null-divergence`. With `G_r = (e_ra)c` the null form is
`Q_ij(a,c) = e_jG_i - e_iG_j + ([e_i,e_j]a)c`. The divergence formula on the slices moves the first
two derivatives to the test, so for `U = |da||c|` the pairing is at most
`2∫U|dv| + 8∫|A|U|v|`. Hölder with (2,2) and (3,6,2) and the slice bounds give the majorant
`H(t) = 10K²‖U(t)‖₂`, on one set of times for all indices and all tests.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Initial (RowHolder.extended)
open Restart.Completed (density leafVolume)
open Wave (Point)
open Wave.Normal

variable {S : ℝ} {P : Product S} {A : Point 3 → Entries} {a c : Point 3 → ℂ}

theorem Product.slice_locallyFinite (P : Product S) {t : ℝ} (ht : t ∈ Icc 0 S) :
    IsLocallyFiniteMeasure (P.μ t) := by
  have hρ : Continuous fun x => density (P.leaf (t,x)) :=
    (contDiffOn_univ.mp ((P.slice_metric ht).toIsMetricOn.density_smooth
      (EuclideanSpace.basisFun (Fin 3) ℝ))).continuous
  exact IsLocallyFiniteMeasure.withDensity_ofReal hρ

/-- The product `U = |da||c|`. -/
def nullWeight (P : Product S) (a c : Point 3 → ℂ) (p : Point 3) : ℝ := ‖P.grad a p‖ * ‖c p‖

theorem nullWeight_nonneg (p : Point 3) : 0 ≤ nullWeight P a c p :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

section Plain

variable {μ : Measure Space} [IsLocallyFiniteMeasure μ]

theorem integrable_term {F : Space → ℂ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    {e : Space → Space} (he : Continuous e) {δ : Space → ℝ} (hδ : Continuous δ) :
    Integrable (fun x => fderiv ℝ F x (e x) + δ x • F x) μ := by
  have h₁ : Continuous fun x => fderiv ℝ F x (e x) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply he
  have h₂ : HasCompactSupport fun x => fderiv ℝ F x (e x) := by
    refine (hc.fderiv ℝ).mono' fun x hx => subset_tsupport _ ?_
    intro h
    refine hx ?_
    change fderiv ℝ F x (e x) = 0
    rw [h]
    rfl
  exact (h₁.integrable_of_hasCompactSupport h₂).add
    ((hδ.smul hF.continuous).integrable_of_hasCompactSupport hc.smul_left)

/-- Two applications of a divergence formula. -/
theorem parts_plain {F₁ F₂ Q R : Space → ℂ} (h₁ : ContDiff ℝ 1 F₁) (h₂ : ContDiff ℝ 1 F₂)
    (c₁ : HasCompactSupport F₁) (c₂ : HasCompactSupport F₂) {e₁ e₂ : Space → Space}
    (k₁ : Continuous e₁) (k₂ : Continuous e₂) {δ₁ δ₂ : Space → ℝ} (l₁ : Continuous δ₁)
    (l₂ : Continuous δ₂)
    (d₁ : ∀ F : Space → ℂ, ContDiff ℝ 1 F → HasCompactSupport F →
      ∫ x, (fderiv ℝ F x (e₁ x) + δ₁ x • F x) ∂μ = 0)
    (d₂ : ∀ F : Space → ℂ, ContDiff ℝ 1 F → HasCompactSupport F →
      ∫ x, (fderiv ℝ F x (e₂ x) + δ₂ x • F x) ∂μ = 0) (hQ : Integrable Q μ)
    (h : ∀ x, Q x = R x + ((fderiv ℝ F₁ x (e₂ x) + δ₂ x • F₁ x) -
      (fderiv ℝ F₂ x (e₁ x) + δ₁ x • F₂ x))) : ∫ x, Q x ∂μ = ∫ x, R x ∂μ := by
  have i₁ := integrable_term (μ := μ) h₁ c₁ k₂ l₂
  have i₂ := integrable_term (μ := μ) h₂ c₂ k₁ l₁
  have hR : Integrable R μ := by
    refine (hQ.sub (i₁.sub i₂)).congr (.of_forall fun x => ?_)
    change Q x - (_ - _) = R x
    rw [h x,add_sub_cancel_right]
  refine (integral_congr_ae (.of_forall h)).trans ((integral_add hR (i₁.sub i₂)).trans ?_)
  rw [integral_sub' i₁ i₂,d₂ F₁ h₁ c₁,d₁ F₂ h₂ c₂,sub_zero,add_zero]

theorem enorm_two_terms {w : ℂ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ‖w‖ ≤ 2 * x + 8 * y) :
    ‖w‖ₑ ≤ 2 * ‖x‖ₑ + 8 * ‖y‖ₑ := by
  rw [← ofReal_norm w,Real.enorm_of_nonneg hx,Real.enorm_of_nonneg hy]
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul (by norm_num)]
  simp

end Plain

section Slice

variable (hA : P.Connection A) (ha : ContDiffOn ℝ ∞ a (strip 0 S))
    (hc : ContDiffOn ℝ ∞ c (strip 0 S)) (i j : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 S) {v : Space → ℂ}
    (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v)

/-- The terms without derivatives of the products `G_r`. -/
def nullRest (P : Product S) (a c : Point 3 → ℂ) (i j : Fin 3) (v : Point 3 → ℂ) (p : Point 3) :
    ℂ := P.commutator i j a p * c p * v p -
      (P.d i a p * P.d j v p - P.d j a p * P.d i v p) * c p -
      (P.frameDiv j p • P.d i a p - P.frameDiv i p • P.d j a p) * c p * v p

theorem slice_continuous {E : Type*} [TopologicalSpace E] {f : Point 3 → E}
    (hf : ContinuousOn f (strip 0 S)) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Continuous fun x : Space => f (t,x) :=
  hf.comp_continuous (f := fun x : Space => ((t,x) : Point 3)) (by fun_prop)
    fun x => ⟨ht,mem_univ x⟩

include ha hc ht hv in
/-- The derivative of the product `(e_ka)cv` along `e_l`. -/
theorem product_deriv (k l : Fin 3) (x : Space) :
    fderiv ℝ (fun y => P.d k a (t,y) * c (t,y) * v y) x (P.e l (t,x)) =
      P.d l (P.d k a) (t,x) * c (t,x) * v x + P.d k a (t,x) * P.d l c (t,x) * v x +
        P.d k a (t,x) * c (t,x) * P.d l (fun p => v p.2) (t,x) := by
  have hx : ((t,x) : Point 3) ∈ strip 0 S := ⟨ht,mem_univ x⟩
  have h₁ := (Product.slice_differentiable (P.d_smooth ha k) hx).hasFDerivAt
  have h₂ := (Product.slice_differentiable hc hx).hasFDerivAt
  have h₃ := ((hv.differentiable (by simp)) x).hasFDerivAt
  have h₄ := congrArg (fun L : Space →L[ℝ] ℂ => L (P.e l (t,x))) ((h₁.mul h₂).mul h₃).fderiv
  refine Eq.trans h₄ ?_
  change (P.d k a (t,x) * c (t,x)) * P.d l (fun p => v p.2) (t,x) +
    v x * (P.d k a (t,x) * P.d l c (t,x) + c (t,x) * P.d l (P.d k a) (t,x)) = _
  ring

include hA ha hc ht hv hs in
/-- Integration by parts moves the derivatives of c to the test. -/
theorem null_parts :
    ∫ x, nullForm (fun k => P.d k a) (fun k => P.d k c) i j (t,x) * v x ∂P.μ t =
      ∫ x, nullRest P a c i j (fun p => v p.2) (t,x) ∂P.μ t := by
  haveI := P.slice_locallyFinite ht
  have hG (k : Fin 3) : ContDiff ℝ 1 fun x => P.d k a (t,x) * c (t,x) * v x :=
    (((slice_smooth (P.d_smooth ha k) ht).mul (slice_smooth hc ht)).mul hv).of_le (by simp)
  have hN : Integrable (fun x => nullForm (fun k => P.d k a) (fun k => P.d k c) i j (t,x) * v x)
      (P.μ t) := by
    have h := (((slice_smooth (P.d_smooth ha i) ht).mul (slice_smooth (P.d_smooth hc j) ht)).sub
      ((slice_smooth (P.d_smooth ha j) ht).mul (slice_smooth (P.d_smooth hc i) ht))).mul hv
    exact h.continuous.integrable_of_hasCompactSupport hs.mul_left
  refine parts_plain (hG i) (hG j) hs.mul_left hs.mul_left
    (slice_smooth (P.smooth_e i) ht).continuous (slice_smooth (P.smooth_e j) ht).continuous
    (slice_continuous (hA.frameDiv_continuous i) ht)
    (slice_continuous (hA.frameDiv_continuous j) ht)
    (fun F hF hF' => P.integral_frame ht i hF hF') (fun F hF hF' => P.integral_frame ht j hF hF')
    hN fun x => ?_
  rw [product_deriv ha hc ht hv i j,product_deriv ha hc ht hv j i,nullForm,nullRest,
    P.commutator_eq (p := ((t,x) : Point 3)) ⟨ht,mem_univ x⟩ ha i j]
  simp only [Complex.real_smul]
  ring

include hA in
/-- The pointwise bound of the terms after integration by parts. -/
theorem nullRest_le {p : Point 3} (hp : p ∈ strip 0 S) (V : Point 3 → ℂ) :
    ‖nullRest P a c i j V p‖ ≤ 2 * (nullWeight P a c p * ‖P.grad V p‖) +
      8 * (‖A p‖ * ‖V p‖ * nullWeight P a c p) := by
  have hg (k : Fin 3) : ‖P.d k a p‖ ≤ ‖P.grad a p‖ := PiLp.norm_apply_le (P.grad a p) k
  have hh (k : Fin 3) : ‖P.d k V p‖ ≤ ‖P.grad V p‖ := PiLp.norm_apply_le (P.grad V p) k
  have h₁ := hA.commutator_le hp i j a
  have h₂ : ‖P.d i a p * P.d j V p - P.d j a p * P.d i V p‖ ≤
      2 * (‖P.grad a p‖ * ‖P.grad V p‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,two_mul]
    exact add_le_add (mul_le_mul (hg i) (hh j) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (hg j) (hh i) (norm_nonneg _) (norm_nonneg _))
  have h₃ : ‖P.frameDiv j p • P.d i a p - P.frameDiv i p • P.d j a p‖ ≤
      4 * ‖A p‖ * ‖P.grad a p‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    have hd (k l : Fin 3) : |P.frameDiv k p| * ‖P.d l a p‖ ≤ 2 * ‖A p‖ * ‖P.grad a p‖ :=
      mul_le_mul (hA.frameDiv_le hp k) (hg l) (norm_nonneg _) (by positivity)
    linarith [hd j i,hd i j]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  simp only [norm_mul]
  have e₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (c p)))
    (norm_nonneg (V p))
  have e₂ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg (c p))
  have e₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (norm_nonneg (c p)))
    (norm_nonneg (V p))
  refine (add_le_add (add_le_add e₁ e₂) e₃).trans (le_of_eq ?_)
  rw [nullWeight]
  ring

include ha hc in
theorem nullWeight_continuous : ContinuousOn (nullWeight P a c) (strip 0 S) :=
  (P.grad_smooth ha).continuousOn.norm.mul hc.continuousOn.norm

include hA ha hc ht hv hs in
/-- The estimate on one slice with the slice norms of A and U. -/
theorem null_slice {K : ℝ} (hK : 0 ≤ K) (h₃ : P.sliceNorm 3 A t ≤ ENNReal.ofReal K)
    (h₆ : eLpNorm v 6 (P.μ t) ≤ ENNReal.ofReal K * P.sliceNorm 2 (P.grad fun p => v p.2) t) :
    ‖∫ x, nullForm (fun k => P.d k a) (fun k => P.d k c) i j (t,x) * v x ∂P.μ t‖ₑ ≤
      ENNReal.ofReal (2 + 8 * K ^ 2) * P.sliceNorm 2 (nullWeight P a c) t *
        P.sliceNorm 2 (P.grad fun p => v p.2) t := by
  let V : Point 3 → ℂ := fun p => v p.2
  have hV : ContDiffOn ℝ ∞ V (strip 0 S) := (hv.comp contDiff_snd).contDiffOn
  have hp (x : Space) : ((t,x) : Point 3) ∈ strip 0 S := ⟨ht,mem_univ x⟩
  have cU := slice_continuous (nullWeight_continuous (P := P) ha hc) ht
  have cV := slice_continuous (P.grad_smooth hV).continuousOn ht
  have cA := slice_continuous hA.smooth.continuousOn ht
  have cv : Continuous v := hv.continuous
  let U : Space → ℝ := fun x => nullWeight P a c (t,x)
  let f₁ : Space → ℝ := fun x => U x * ‖P.grad V (t,x)‖
  let f₂ : Space → ℝ := fun x => ‖A (t,x)‖ * ‖v x‖
  let f₃ : Space → ℝ := fun x => f₂ x * U x
  have cf₁ : Continuous f₁ := cU.mul cV.norm
  have n₁ : eLpNorm f₁ 1 (P.μ t) ≤ eLpNorm U 2 (P.μ t) * P.sliceNorm 2 (P.grad V) t :=
    Initial.RowHolder.extended (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1)
      cU.aestronglyMeasurable cV.aestronglyMeasurable
      (.of_forall fun x => by rw [norm_mul,norm_norm])
  have n₂ : eLpNorm f₂ 2 (P.μ t) ≤ P.sliceNorm 3 A t * eLpNorm v 6 (P.μ t) :=
    Initial.RowHolder.extended (by rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]; norm_num) cA.aestronglyMeasurable
      cv.aestronglyMeasurable (.of_forall fun x => by rw [norm_mul,norm_norm,norm_norm])
  have n₃ : eLpNorm f₃ 1 (P.μ t) ≤ eLpNorm f₂ 2 (P.μ t) * eLpNorm U 2 (P.μ t) :=
    Initial.RowHolder.extended (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1)
      (cA.norm.mul cv.norm).aestronglyMeasurable cU.aestronglyMeasurable
      (.of_forall fun x => (norm_mul _ _).le)
  have hU (x : Space) : 0 ≤ U x := nullWeight_nonneg _
  have hle : ‖∫ x, nullRest P a c i j V (t,x) ∂P.μ t‖ₑ ≤
      2 * eLpNorm f₁ 1 (P.μ t) + 8 * eLpNorm f₃ 1 (P.μ t) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_one_eq_lintegral_enorm,
      ← lintegral_const_mul' _ _ (by simp),← lintegral_const_mul' _ _ (by simp),
      ← lintegral_add_left (cf₁.enorm.measurable.const_mul 2)]
    exact lintegral_mono fun x => enorm_two_terms (mul_nonneg (hU x) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hU x))
      (nullRest_le (c := c) (a := a) hA i j (hp x) V)
  rw [null_parts hA ha hc i j ht hv hs]
  refine hle.trans ?_
  have hfin : eLpNorm f₃ 1 (P.μ t) ≤ ENNReal.ofReal K * (ENNReal.ofReal K *
      P.sliceNorm 2 (P.grad V) t) * eLpNorm U 2 (P.μ t) :=
    n₃.trans (mul_le_mul_left (n₂.trans (mul_le_mul' h₃ h₆)) _)
  refine (add_le_add (mul_le_mul_right n₁ 2) (mul_le_mul_right hfin 8)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow hK]
  simp only [ENNReal.ofReal_ofNat]
  change _ = _ * eLpNorm U 2 (P.μ t) * P.sliceNorm 2 (P.grad V) t
  ring

end Slice

theorem square_extended {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, f x ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero
  simpa using h

/-- For lapse at least 1/2 the norm in `L²(dt;L²)` is at most √2 times the norm in `L²(dℳ)`. -/
theorem Product.mixed_square {Λ : ℝ} (hP : P.Regular Λ) {U : Point 3 → ℝ}
    (hU : AEStronglyMeasurable U (volume.restrict (strip 0 S))) :
    P.mixed 2 2 U ≤ ENNReal.ofReal √2 * eLpNorm U 2 P.vol := by
  have h₁ : P.mixed 2 2 U ^ 2 = ∫⁻ t in Icc 0 S, ∫⁻ x, ‖U (t,x)‖ₑ ^ 2 ∂P.μ t := by
    rw [mixed,square_extended]
    exact lintegral_congr fun t => square_lintegral _ _
  have h₂ : eLpNorm U 2 P.vol ^ 2 =
      ∫⁻ t in Icc 0 S, ∫⁻ x, ENNReal.ofReal (P.n (t,x)) * ‖U (t,x)‖ₑ ^ 2 ∂P.μ t := by
    rw [square_lintegral]
    exact P.vol_slices (hU.enorm.pow_const 2)
  have h₃ : P.mixed 2 2 U ^ 2 ≤ 2 * eLpNorm U 2 P.vol ^ 2 := by
    rw [h₁,h₂,← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono_ae' measurableSet_Icc (.of_forall fun t ht => ?_)
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun x => ?_
    have hn := (hP.lapse (p := (t,x)) ⟨ht,mem_univ x⟩).1
    have h : (1:ℝ≥0∞) ≤ 2 * ENNReal.ofReal (P.n (t,x)) := by
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.one_le_ofReal.mpr (by linarith)
    calc ‖U (t,x)‖ₑ ^ 2 = 1 * ‖U (t,x)‖ₑ ^ 2 := (one_mul _).symm
      _ ≤ 2 * ENNReal.ofReal (P.n (t,x)) * ‖U (t,x)‖ₑ ^ 2 := mul_le_mul_left h _
      _ = _ := mul_assoc _ _ _
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (h₃.trans (le_of_eq ?_))
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
  simp

/-- **Lemma** `st:fd163-1:null-divergence`. One nonnegative measurable majorant for the pairings of
the null forms `Q_ij(a,c)` with all compact smooth tests, at almost every time. -/
theorem null_divergence {K : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (D : AtomData P K X)
    (ha : ContDiffOn ℝ ∞ a (strip 0 S)) (hc : ContDiffOn ℝ ∞ c (strip 0 S))
    (ha₄ : MemLp (P.grad a) 4 P.vol) (hc₄ : MemLp c 4 P.vol) :
    ∃ H : ℝ → ℝ, Measurable H ∧ (∀ t, 0 ≤ H t) ∧
      eLpNorm H 2 (volume.restrict (Icc 0 S)) ≤
        ENNReal.ofReal (16 * K ^ 2) * eLpNorm (P.grad a) 4 P.vol * eLpNorm c 4 P.vol ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ i j : Fin 3, ∀ v : Space → ℂ, ContDiff ℝ ∞ v →
        HasCompactSupport v →
        ‖∫ x, nullForm (fun k => P.d k a) (fun k => P.d k c) i j (t,x) * v x ∂P.μ t‖ₑ ≤
          ENNReal.ofReal (H t) * P.sliceNorm 2 (P.grad fun p => v p.2) t := by
  have hK : 1 ≤ K := D.one_le
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let U := nullWeight P a c
  have hU : ContinuousOn U (strip 0 S) := nullWeight_continuous ha hc
  have hUm : AEStronglyMeasurable U (volume.restrict (strip 0 S)) :=
    hU.aestronglyMeasurable (strip_measurable S)
  have hU₂ : eLpNorm U 2 P.vol ≤ eLpNorm (P.grad a) 4 P.vol * eLpNorm c 4 P.vol :=
    Initial.RowHolder.extended (by rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]; norm_num) ha₄.1 hc₄.1
      (.of_forall fun p => (Real.norm_of_nonneg (nullWeight_nonneg p)).le)
  have hm := P.mixed_square D.regular hUm
  have hfin : P.mixed 2 2 U < ⊤ := (hm.trans (mul_le_mul_right hU₂ _)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ha₄.2 hc₄.2))
  have hum : AEMeasurable (P.sliceNorm 2 U) (volume.restrict (Icc 0 S)) :=
    P.sliceNorm_measurable hUm two_ne_zero ENNReal.ofNat_ne_top
  let u := hum.mk _
  have hu : P.sliceNorm 2 U =ᵐ[volume.restrict (Icc 0 S)] u := hum.ae_eq_mk
  have hut : ∀ᵐ t ∂volume.restrict (Icc 0 S), P.sliceNorm 2 U t < ⊤ := by
    have h : ∫⁻ t in Icc 0 S, P.sliceNorm 2 U t ^ 2 < ⊤ := by
      have h' : ∫⁻ t in Icc 0 S, P.sliceNorm 2 U t ^ 2 = P.mixed 2 2 U ^ 2 := by
        rw [Product.mixed,square_extended]
      rw [h']
      exact ENNReal.pow_lt_top hfin
    filter_upwards [ae_lt_top' (hum.pow_const 2) h.ne] with t ht
    exact (ENNReal.pow_lt_top_iff.mp ht).resolve_right two_ne_zero
  refine ⟨fun t => (2 + 8 * K ^ 2) * (u t).toReal,
    hum.measurable_mk.ennreal_toReal.const_mul _,fun t => by positivity,?_,?_⟩
  · have h : eLpNorm (fun t => (2 + 8 * K ^ 2) * (u t).toReal) 2 (volume.restrict (Icc 0 S)) =
        ENNReal.ofReal (2 + 8 * K ^ 2) * P.mixed 2 2 U := by
      have h₁ : eLpNorm (fun t => (2 + 8 * K ^ 2) * (u t).toReal) 2 (volume.restrict (Icc 0 S)) =
          ‖(2 + 8 * K ^ 2 : ℝ)‖ₑ * eLpNorm (fun t => (u t).toReal) 2 (volume.restrict (Icc 0 S)) :=
        eLpNorm_const_smul (2 + 8 * K ^ 2 : ℝ) (fun t => (u t).toReal) 2 _
      rw [h₁,Real.enorm_of_nonneg (by positivity)]
      refine congrArg (_ * ·) (eLpNorm_congr_enorm_ae ?_)
      filter_upwards [hu,hut] with t ht ht'
      rw [← ht,enorm_eq_self,Real.enorm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ht'.ne]
    rw [h]
    refine (mul_le_mul_right (hm.trans (mul_le_mul_right hU₂ _)) _).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← mul_assoc]
    refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
    have hs : √2 ≤ 8/5 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 + 8 * K ^ 2)]
  · have hA₃ : ∀ᵐ t ∂volume.restrict (Icc 0 S), P.sliceNorm 3 D.A t ≤ ENNReal.ofReal K := by
      have h := D.estimates.array
      rw [Product.mixed,eLpNorm_exponent_top] at h
      filter_upwards [enorm_ae_le_eLpNormEssSup (P.sliceNorm 3 D.A) (volume.restrict (Icc 0 S))]
        with t ht
      rw [enorm_eq_self] at ht
      exact ht.trans h
    filter_upwards [ae_restrict_mem measurableSet_Icc,hu,hut,hA₃] with t ht h₁ h₂ h₃ i j v hv hs
    refine (null_slice D.connection ha hc i j ht hv hs hK₀ h₃
      (D.estimates.sobolev t ht v hv hs)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity),← h₁,ENNReal.ofReal_toReal h₂.ne]

end Curvature.ProductSlab.FixedPhase
