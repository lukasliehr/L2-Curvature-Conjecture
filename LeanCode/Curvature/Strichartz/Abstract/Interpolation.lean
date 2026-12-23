import Curvature.Strichartz.Background

/-!
# Interpolation for two simple tests

Theorem `sc:strichartz:interpolation`. A linear map on the common classes of `L¹` and `L²`
with an `L¹ → L^∞` and an `L² → L²` bound satisfies the bilinear `L^{4/3} × L^{4/3}` estimate on
simple functions with finite measure supports. The powers of the values of both tests form an
entire family, and the three lines theorem is applied to the resulting finite exponential sum.
No normalization of the tests is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Strichartz.Abstract

open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)

section Classes

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The common classes of `L¹` and `L²`, as a subspace of `L²`. -/
def common (μ : Measure X) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f | MemLp f 1 μ}
  add_mem' {f g} hf hg := (memLp_congr_ae (Lp.coeFn_add f g)).mpr (MemLp.add hf hg)
  zero_mem' := (memLp_congr_ae (Lp.coeFn_zero ℂ 2 μ)).mpr MemLp.zero
  smul_mem' c f hf := (memLp_congr_ae (Lp.coeFn_smul c f)).mpr (MemLp.const_smul hf c)

theorem simple_memLp {f : SimpleFunc X ℂ} (hf : f.FinMeasSupp μ) {p : ℝ≥0∞} (h₀ : p ≠ 0)
    (h₁ : p ≠ ⊤) : MemLp f p μ :=
  (SimpleFunc.memLp_iff_finMeasSupp h₀ h₁).mpr hf

/-- The class of a simple function with support of finite measure. -/
def simpleClass (f : SimpleFunc X ℂ) (hf : f.FinMeasSupp μ) : common μ :=
  ⟨(simple_memLp hf two_ne_zero ENNReal.ofNat_ne_top).toLp f,
    (memLp_congr_ae (MemLp.coeFn_toLp (simple_memLp hf two_ne_zero ENNReal.ofNat_ne_top))).mpr
      (simple_memLp hf one_ne_zero ENNReal.one_ne_top)⟩

theorem simpleClass_coe (f : SimpleFunc X ℂ) (hf : f.FinMeasSupp μ) :
    ((simpleClass f hf : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] f :=
  MemLp.coeFn_toLp (simple_memLp hf two_ne_zero ENNReal.ofNat_ne_top)

theorem coe_combination {ι : Type*} (s : Finset ι) (c : ι → ℂ) (v : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, c i • v i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => ∑ i ∈ s, c i * v i x := by
  have h : ∀ᵐ x ∂μ, ∀ i ∈ s, (c i • v i : Lp ℂ 2 μ) x = c i * v i x :=
    (Finset.eventually_all s).mpr fun i _ => Lp.coeFn_smul (c i) (v i)
  filter_upwards [Lp.coeFn_fun_finsetSum s fun i => c i • v i,h] with x h₁ h₂
  rw [h₁]
  exact Finset.sum_congr rfl h₂

open scoped Classical in
/-- The indicator of one nonzero value. -/
def unitAt (a b : ℂ) : ℂ := if b = a ∧ a ≠ 0 then 1 else 0

theorem unitAt_zero (a : ℂ) : unitAt a 0 = 0 :=
  if_neg fun h => h.2 h.1.symm

theorem unitAt_sum {S : Finset ℂ} {φ : ℂ → ℂ} (hφ : φ 0 = 0) {b : ℂ} (hb : b ∈ S) :
    ∑ a ∈ S, φ a * unitAt a b = φ b := by
  rw [Finset.sum_eq_single_of_mem b hb fun a _ ha => by
    rw [unitAt,if_neg fun h => ha h.1.symm,mul_zero]]
  by_cases h : b = 0
  · rw [h,hφ,zero_mul]
  · rw [unitAt,if_pos ⟨rfl,h⟩,mul_one]

theorem simpleClass_expansion {f : SimpleFunc X ℂ} (hf : f.FinMeasSupp μ) {φ : ℂ → ℂ}
    (hφ : φ 0 = 0) : simpleClass (f.map φ) (hf.map hφ) =
      ∑ a ∈ f.range, φ a • simpleClass (f.map (unitAt a)) (hf.map (unitAt_zero a)) := by
  refine Subtype.ext (Lp.ext ?_)
  have h : ∀ᵐ x ∂μ, ∀ a ∈ f.range,
      (simpleClass (f.map (unitAt a)) (hf.map (unitAt_zero a)) : Lp ℂ 2 μ) x = unitAt a (f x) :=
    (Finset.eventually_all _).mpr fun a _ => simpleClass_coe _ _
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul]
  filter_upwards [simpleClass_coe (f.map φ) (hf.map hφ),h,coe_combination f.range φ
    fun a => (simpleClass (f.map (unitAt a)) (hf.map (unitAt_zero a)) : Lp ℂ 2 μ)] with x h₁ h₂ h₃
  rw [h₁,h₃,Finset.sum_congr rfl fun a ha => by rw [h₂ a ha]]
  exact (unitAt_sum hφ (f.mem_range_self x)).symm

end Classes

section Power

/-- The entire family of powers of a value, equal to zero at zero. -/
def power (z a : ℂ) : ℂ :=
  if a = 0 then 0 else a / ‖a‖ * Complex.exp (4/3 * (1-z/2) * Real.log ‖a‖)

theorem power_zero (z : ℂ) : power z 0 = 0 := if_pos rfl

theorem power_differentiable (a : ℂ) : Differentiable ℂ fun z => power z a := by
  unfold power
  split_ifs
  · exact differentiable_const 0
  · fun_prop

theorem power_norm {z : ℂ} (h₁ : z.re ≤ 1) (a : ℂ) :
    ‖power z a‖ = ‖a‖ ^ (4/3 * (1-z.re/2) : ℝ) := by
  by_cases ha : a = 0
  · rw [ha,power_zero,norm_zero,Real.zero_rpow]
    exact (by linarith : (0:ℝ) < 4/3 * (1-z.re/2)).ne'
  · have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have he : (4/3 * (1-z/2) * Real.log ‖a‖ : ℂ).re = Real.log ‖a‖ * (4/3 * (1-z.re/2)) := by
      have hc : (4/3 * (1-z/2) : ℂ) = ((4/3 : ℝ) : ℂ) * (1-z*((1/2 : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hc,Complex.re_mul_ofReal,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re,
        Complex.re_mul_ofReal]
      ring
    rw [power,if_neg ha,norm_mul,norm_div,Complex.norm_real,norm_norm,div_self hn.ne',one_mul,
      Complex.norm_exp,he,← Real.rpow_def_of_pos hn]

theorem power_half (a : ℂ) : power (1/2) a = a := by
  by_cases ha : a = 0
  · rw [ha,power_zero]
  · have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have he : (4/3 * (1-1/2/2) * Real.log ‖a‖ : ℂ) = ((Real.log ‖a‖ : ℝ) : ℂ) := by ring
    rw [power,if_neg ha,he,← Complex.ofReal_exp,Real.exp_log hn]
    exact div_mul_cancel₀ a (Complex.ofReal_ne_zero.mpr hn.ne')

theorem power_bound {z : ℂ} (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1) (a : ℂ) :
    ‖power z a‖ ≤ max 1 (‖a‖ ^ (4/3 : ℝ)) := by
  rw [power_norm h₁]
  rcases le_total ‖a‖ 1 with h | h
  · exact (Real.rpow_le_one (norm_nonneg a) h (by linarith)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans (le_max_right _ _)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem power_eLpNorm {z : ℂ} (h₁ : z.re ≤ 1) (f : SimpleFunc X ℂ) {p : ℝ≥0∞}
    (hp : p * ENNReal.ofReal (4/3 * (1-z.re/2)) = 4/3) :
    eLpNorm (f.map (power z)) p μ = eLpNorm f (4/3) μ ^ (4/3 * (1-z.re/2) : ℝ) := by
  have h := eLpNorm_norm_rpow (p := p) (μ := μ) f (by linarith : (0:ℝ) < 4/3 * (1-z.re/2))
  rw [hp] at h
  refine Eq.trans (eLpNorm_congr_norm_ae (.of_forall fun x => ?_)) h
  rw [SimpleFunc.map_apply,power_norm h₁,Real.norm_of_nonneg (by positivity)]

end Power

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem enorm_integral_mul_le {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] {u w : Y → ℂ}
    (hu : AEStronglyMeasurable u ν) (hw : AEStronglyMeasurable w ν) :
    ‖∫ y, u y * w y ∂ν‖ₑ ≤ eLpNorm u p ν * eLpNorm w q ν := by
  have h : eLpNorm (u • w) 1 ν ≤ eLpNorm u p ν * eLpNorm w q ν :=
    eLpNorm_smul_le_mul_eLpNorm (𝕜 := ℂ) (E := ℂ) hw hu
  have he : (fun y => u y * w y) = u • w := funext fun y => rfl
  rw [he]
  exact (enorm_integral_le_lintegral_enorm _).trans (eLpNorm_one_eq_lintegral_enorm.symm.trans_le h)

section Family

variable (A : common μ →ₗ[ℂ] Lp ℂ 2 ν) {f : SimpleFunc X ℂ} {g : SimpleFunc Y ℂ}
    (hf : f.FinMeasSupp μ) (hg : g.FinMeasSupp ν)

/-- The pairing of the image of one value of the first test with one value of the second. -/
def coefficient (g : SimpleFunc Y ℂ) (a b : ℂ) : ℂ :=
  ∫ y, A (simpleClass (f.map (unitAt a)) (hf.map (unitAt_zero a))) y * unitAt b (g y) ∂ν

include hg in
theorem pairing_expansion {φ γ : ℂ → ℂ} (hφ : φ 0 = 0) (hγ : γ 0 = 0) :
    ∫ y, A (simpleClass (f.map φ) (hf.map hφ)) y * (g.map γ) y ∂ν =
      ∑ a ∈ f.range, ∑ b ∈ g.range, φ a * γ b * coefficient A hf g a b := by
  have hi (a b : ℂ) : Integrable (fun y => φ a * γ b *
      (A (simpleClass (f.map (unitAt a)) (hf.map (unitAt_zero a))) y * unitAt b (g y))) ν :=
    ((Lp.memLp _).integrable_mul (simple_memLp (hg.map (unitAt_zero b)) two_ne_zero
      ENNReal.ofNat_ne_top)).const_mul _
  have he : (fun y => A (simpleClass (f.map φ) (hf.map hφ)) y * (g.map γ) y) =ᵐ[ν]
      fun y => ∑ a ∈ f.range, ∑ b ∈ g.range, φ a * γ b *
        (A (simpleClass (f.map (unitAt a)) (hf.map (unitAt_zero a))) y * unitAt b (g y)) := by
    rw [simpleClass_expansion hf hφ,map_sum]
    simp only [map_smul]
    filter_upwards [coe_combination f.range φ fun a =>
      A (simpleClass (f.map (unitAt a)) (hf.map (unitAt_zero a)))] with y hy
    rw [hy,SimpleFunc.map_apply,← unitAt_sum hγ (g.mem_range_self y),Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [integral_congr_ae he,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

/-- The entire function to which the three lines theorem is applied. -/
def family (g : SimpleFunc Y ℂ) (z : ℂ) : ℂ :=
  ∑ a ∈ f.range, ∑ b ∈ g.range, power z a * power z b * coefficient A hf g a b

theorem family_differentiable : Differentiable ℂ (family A hf g) :=
  Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun b _ =>
    ((power_differentiable a).mul (power_differentiable b)).mul_const _

theorem family_bounded : BddAbove ((norm ∘ family A hf g) '' verticalClosedStrip 0 1) := by
  refine ⟨∑ a ∈ f.range, ∑ b ∈ g.range, max 1 (‖a‖ ^ (4/3 : ℝ)) * max 1 (‖b‖ ^ (4/3 : ℝ)) *
    ‖coefficient A hf g a b‖,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ => ?_))
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (power_bound hz.1 hz.2 a)
    (power_bound hz.1 hz.2 b) (norm_nonneg _) (by positivity)) (norm_nonneg _)

include hg in
theorem family_eq (z : ℂ) : family A hf g z =
    ∫ y, A (simpleClass (f.map (power z)) (hf.map (power_zero z))) y * (g.map (power z)) y ∂ν :=
  (pairing_expansion A hf hg (power_zero z) (power_zero z)).symm

include hg in
theorem family_half : family A hf g (1/2) = ∫ y, A (simpleClass f hf) y * g y ∂ν := by
  have h : f.map (power (1/2)) = f := SimpleFunc.ext fun x => power_half (f x)
  have h' : g.map (power (1/2)) = g := SimpleFunc.ext fun x => power_half (g x)
  rw [family_eq A hf hg]
  simp only [h,h']

end Family

/-- The bilinear estimate at the midpoint, with the extended norms of both tests. -/
theorem interpolation {M₀ M₁ : ℝ} (h₀ : 0 ≤ M₀) (h₁ : 0 ≤ M₁) (A : common μ →ₗ[ℂ] Lp ℂ 2 ν)
    (hb : ∀ f : common μ, eLpNorm (A f) ⊤ ν ≤
      ENNReal.ofReal M₀ * eLpNorm (f : Lp ℂ 2 μ) 1 μ)
    (hs : ∀ f : common μ, eLpNorm (A f) 2 ν ≤
      ENNReal.ofReal M₁ * eLpNorm (f : Lp ℂ 2 μ) 2 μ)
    {f : SimpleFunc X ℂ} {g : SimpleFunc Y ℂ} (hf : f.FinMeasSupp μ) (hg : g.FinMeasSupp ν) :
    ‖∫ y, A (simpleClass f hf) y * g y ∂ν‖ ≤ M₀ ^ (1/2 : ℝ) * M₁ ^ (1/2 : ℝ) *
      (eLpNorm f (4/3) μ).toReal * (eLpNorm g (4/3) ν).toReal := by
  have h43 : (4/3 : ℝ≥0∞) = ENNReal.ofReal (4/3) := by
    rw [ENNReal.ofReal_div_of_pos three_pos]; norm_num
  have h0' : (4/3 : ℝ≥0∞) ≠ 0 := by rw [h43]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have h1' : (4/3 : ℝ≥0∞) ≠ ⊤ := by rw [h43]; exact ENNReal.ofReal_ne_top
  set P := (eLpNorm f (4/3) μ).toReal with hP
  set Q := (eLpNorm g (4/3) ν).toReal with hQ
  have hP₀ : 0 ≤ P := ENNReal.toReal_nonneg
  have hQ₀ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hP' : eLpNorm f (4/3) μ = ENNReal.ofReal P :=
    (ENNReal.ofReal_toReal (simple_memLp hf h0' h1').eLpNorm_ne_top).symm
  have hQ' : eLpNorm g (4/3) ν = ENNReal.ofReal Q :=
    (ENNReal.ofReal_toReal (simple_memLp hg h0' h1').eLpNorm_ne_top).symm
  have key {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 1] {M : ℝ} (hM : 0 ≤ M) {z : ℂ}
      (hz : z.re ≤ 1) (hA : ∀ f : common μ, eLpNorm (A f) p ν ≤
        ENNReal.ofReal M * eLpNorm (f : Lp ℂ 2 μ) q μ)
      (hq : q * ENNReal.ofReal (4/3 * (1-z.re/2)) = 4/3) :
      ‖family A hf g z‖ ≤ M * (P * Q) ^ (4/3 * (1-z.re/2) : ℝ) := by
    have hpos : (0:ℝ) ≤ 4/3 * (1-z.re/2) := by linarith
    have h := enorm_integral_mul_le (p := p) (q := q)
      (Lp.aestronglyMeasurable (A (simpleClass (f.map (power z)) (hf.map (power_zero z)))))
      (g.map (power z)).aestronglyMeasurable
    rw [← family_eq A hf hg] at h
    have h' := h.trans (mul_le_mul_left (hA _) _)
    rw [eLpNorm_congr_ae (simpleClass_coe _ _),power_eLpNorm hz f hq,power_eLpNorm hz g hq,hP',hQ',
      ENNReal.ofReal_rpow_of_nonneg hP₀ hpos,ENNReal.ofReal_rpow_of_nonneg hQ₀ hpos,
      ← ENNReal.ofReal_mul hM,← ENNReal.ofReal_mul (by positivity),← ofReal_norm] at h'
    rw [Real.mul_rpow hP₀ hQ₀,← mul_assoc]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'
  have ha (z : ℂ) (hz : z.re = 0) : ‖family A hf g z‖ ≤ M₀ * (P * Q) ^ (4/3 : ℝ) := by
    have h := key (p := ⊤) (q := 1) h₀ (z := z) (by rw [hz]; exact zero_le_one) hb (by
      rw [hz,h43,one_mul]; norm_num)
    rwa [hz,zero_div,sub_zero,mul_one] at h
  have hc (z : ℂ) (hz : z.re = 1) : ‖family A hf g z‖ ≤ M₁ * (P * Q) ^ (2/3 : ℝ) := by
    have h := key (p := 2) (q := 2) h₁ (z := z) hz.le hs (by
      rw [hz,h43,← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul zero_le_two]; norm_num)
    rw [hz] at h
    norm_num at h ⊢
    exact h
  have h := three_lines (F := family A hf g) (z := 1/2) zero_lt_one
    (by constructor <;> norm_num) (family_differentiable A hf).diffContOnCl
    (family_bounded A hf) ha hc
  rw [family_half A hf hg] at h
  refine h.trans (le_of_eq ?_)
  have ht : ((1/2 : ℂ).re-0)/(1-0) = (1/2 : ℝ) := by norm_num
  rw [ht,(by norm_num : (1:ℝ)-1/2 = 1/2),Real.mul_rpow h₀ (by positivity),
    Real.mul_rpow h₁ (by positivity),← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity)]
  have hs : (P * Q) ^ (4/3 * (1/2) : ℝ) * (P * Q) ^ (2/3 * (1/2) : ℝ) = P * Q := by
    rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
    norm_num
  linear_combination (M₀ ^ (1/2 : ℝ) * M₁ ^ (1/2 : ℝ)) * hs

/-- The same estimate in extended form. -/
theorem interpolation_enorm {M₀ M₁ : ℝ} (h₀ : 0 ≤ M₀) (h₁ : 0 ≤ M₁) (A : common μ →ₗ[ℂ] Lp ℂ 2 ν)
    (hb : ∀ f : common μ, eLpNorm (A f) ⊤ ν ≤
      ENNReal.ofReal M₀ * eLpNorm (f : Lp ℂ 2 μ) 1 μ)
    (hs : ∀ f : common μ, eLpNorm (A f) 2 ν ≤
      ENNReal.ofReal M₁ * eLpNorm (f : Lp ℂ 2 μ) 2 μ)
    {f : SimpleFunc X ℂ} {g : SimpleFunc Y ℂ} (hf : f.FinMeasSupp μ) (hg : g.FinMeasSupp ν) :
    ‖∫ y, A (simpleClass f hf) y * g y ∂ν‖ₑ ≤ ENNReal.ofReal (M₀ ^ (1/2 : ℝ) * M₁ ^ (1/2 : ℝ)) *
      eLpNorm f (4/3) μ * eLpNorm g (4/3) ν := by
  have h43 : (4/3 : ℝ≥0∞) = ENNReal.ofReal (4/3) := by
    rw [ENNReal.ofReal_div_of_pos three_pos]; norm_num
  have h0' : (4/3 : ℝ≥0∞) ≠ 0 := by rw [h43]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have h1' : (4/3 : ℝ≥0∞) ≠ ⊤ := by rw [h43]; exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal (simple_memLp hf h0' h1').eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal (simple_memLp hg h0' h1').eLpNorm_ne_top,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (interpolation h₀ h₁ A hb hs hf hg)

end Curvature.Strichartz.Abstract
