import Curvature.Strichartz.Abstract.Bound
import Curvature.Strichartz.Abstract.Rounding

/-!
# The `L⁴` estimate by the `TT*` argument

Theorem `sc:strichartz:TTstar`. The joint realization is tested against the cubes of its
truncated simple approximants. The energy bound makes the support of each test finite, the
adjoint estimate bounds the `L⁴` norm of each approximant, and Fatou's lemma passes to the
realization. The realizations of all vectors define one linear map into `L⁴` of the product.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

noncomputable section

namespace Curvature.Strichartz.Abstract

open Sobolev (pairing)

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace X] {I : Set ℝ} {μ : I → Measure X} {ν : Measure (I × X)}
    {U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (μ t)} {E D : ℝ} {h : H} {v : I × X → ℂ}

/-- The approximant restricted to a bounded time window. -/
def truncated (v : I × X → ℂ) (n : ℕ) : SimpleFunc (I × X) ℂ :=
  (complexApproximant v n).restrict {z | |z.1.val| ≤ n}

theorem window_measurable (n : ℕ) : MeasurableSet {z : I × X | |z.1.val| ≤ n} :=
  measurableSet_le (continuous_abs.measurable.comp (measurable_subtype_coe.comp measurable_fst))
    measurable_const

theorem truncated_apply (v : I × X → ℂ) (n : ℕ) (z : I × X) :
    truncated v n z = {z : I × X | |z.1.val| ≤ n}.indicator (complexApproximant v n) z :=
  SimpleFunc.restrict_apply _ (window_measurable n) z

theorem truncated_outside {n : ℕ} {z : I × X} (hz : ¬ |z.1.val| ≤ n) : truncated v n z = 0 := by
  rw [truncated_apply]
  exact indicator_of_notMem (s := {z : I × X | |z.1.val| ≤ n}) hz _

theorem truncated_inside {n : ℕ} {z : I × X} (hz : |z.1.val| ≤ n) :
    truncated v n z = complexApproximant v n z := by
  rw [truncated_apply]
  exact indicator_of_mem (s := {z : I × X | |z.1.val| ≤ n}) hz _

theorem truncated_le (hv : Measurable v) (n : ℕ) (z : I × X) : ‖truncated v n z‖ ≤ ‖v z‖ := by
  by_cases hz : |z.1.val| ≤ n
  · rw [truncated_inside hz]
    exact complexApproximant_le hv n z
  · rw [truncated_outside hz,norm_zero]
    exact norm_nonneg _

theorem truncated_sq (hv : Measurable v) (n : ℕ) (z : I × X) :
    ‖truncated v n z‖ ^ 2 ≤ (v z * conj (truncated v n z)).re := by
  by_cases hz : |z.1.val| ≤ n
  · rw [truncated_inside hz]
    exact complexApproximant_sq hv n z
  · rw [truncated_outside hz]
    simp

theorem truncated_tendsto (hv : Measurable v) (z : I × X) :
    Tendsto (fun n => truncated v n z) atTop (𝓝 (v z)) := by
  refine (complexApproximant_tendsto hv z).congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|z.1.val|⌉₊] with n hn
  exact (truncated_inside ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))).symm

theorem bounded_window (hI : I.OrdConnected) (n : ℕ) : Window I (I ∩ Icc (-(n:ℝ)) n) :=
  ⟨hI.inter ordConnected_Icc,inter_subset_left,(Metric.isBounded_Icc _ _).subset inter_subset_right⟩

/-- The energy bound gives finite `L²` norm over a bounded window. -/
theorem truncated_memLp (S : Slices I μ ν) (hE : ∀ t h, ‖U t h‖ ≤ E * ‖h‖)
    (hv : Realizes U h v) (n : ℕ) : MemLp (truncated v n) 2 ν := by
  refine ⟨(truncated v n).aestronglyMeasurable,?_⟩
  let B : Set I := Subtype.val ⁻¹' (I ∩ Icc (-(n:ℝ)) n)
  have hB : MeasurableSet B :=
    measurable_subtype_coe (bounded_window S.interval n).connected.measurableSet
  have hs (t : I) : sliceNorm μ (truncated v n) 2 t ^ (2:ℝ) ≤
      B.indicator (fun _ => ENNReal.ofReal (E * ‖h‖) ^ (2:ℝ)) t := by
    by_cases ht : |t.val| ≤ n
    · rw [indicator_of_mem (s := B) ⟨t.property,abs_le.mp ht⟩]
      refine ENNReal.rpow_le_rpow ?_ zero_le_two
      calc sliceNorm μ (truncated v n) 2 t ≤ eLpNorm (fun x => v (t,x)) 2 (μ t) :=
            eLpNorm_mono fun x => truncated_le hv.1 n (t,x)
        _ = ‖U t h‖ₑ := by rw [eLpNorm_congr_ae (hv.2 t),← Lp.enorm_def]
        _ ≤ ENNReal.ofReal (E * ‖h‖) := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hE t h)
    · have h₀ : sliceNorm μ (truncated v n) 2 t = 0 := by
        have he : (fun x => truncated v n (t,x)) = 0 :=
          funext fun x => truncated_outside (v := v) (z := (t,x)) ht
        rw [sliceNorm,he,eLpNorm_zero]
      rw [h₀,ENNReal.zero_rpow_of_pos two_pos]
      exact zero_le
  have hi := S.sliceNorm_integral one_le_two (truncated v n).measurable
  rw [ENNReal.ofReal_ofNat] at hi
  have hf : eLpNorm (truncated v n) 2 ν ^ (2:ℝ) < ⊤ := by
    rw [← hi]
    refine (lintegral_mono hs).trans_lt ?_
    rw [lintegral_indicator_const hB]
    refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top) ?_
    have hw := S.window_measure (bounded_window S.interval n)
    exact hw.1.trans_lt hw.2
  by_contra hc
  rw [not_lt,top_le_iff] at hc
  rw [hc,ENNReal.top_rpow_of_pos two_pos] at hf
  exact lt_irrefl _ hf

/-- The cube of the truncated approximant. -/
def cubicTest (v : I × X → ℂ) (n : ℕ) : SimpleFunc (I × X) ℂ :=
  (truncated v n).map fun c => ((‖c‖ ^ 2 : ℝ) : ℂ) * c

theorem cubicTest_apply (n : ℕ) (z : I × X) :
    cubicTest v n z = ((‖truncated v n z‖ ^ 2 : ℝ) : ℂ) * truncated v n z := rfl

theorem cubicTest_test (S : Slices I μ ν) (hE : ∀ t h, ‖U t h‖ ≤ E * ‖h‖)
    (hv : Realizes U h v) (n : ℕ) :
    TestOn ν (cubicTest v n) (Function.support (truncated v n)) (I ∩ Icc (-(n:ℝ)) n) where
  measurable := (cubicTest v n).measurable
  finite_range := (cubicTest v n).finite_range
  set_measurable := (truncated v n).measurableSet_support
  set_finite := (truncated v n).measure_support_lt_top_of_memLp (truncated_memLp S hE hv n)
    two_ne_zero ENNReal.ofNat_ne_top
  window := bounded_window S.interval n
  over z hz := by
    by_contra hc
    exact hz (truncated_outside fun ha => hc ⟨z.1.property,abs_le.mp ha⟩)
  vanishes z hz := by
    rw [cubicTest_apply,Function.notMem_support.mp hz,mul_zero]

theorem cubicTest_norm (n : ℕ) :
    eLpNorm (cubicTest v n) (4/3) ν = eLpNorm (truncated v n) 4 ν ^ (3:ℝ) := by
  have hq : (4/3 : ℝ≥0∞) * ENNReal.ofReal 3 = 4 := by
    rw [ENNReal.ofReal_ofNat]
    exact ENNReal.div_mul_cancel three_ne_zero ENNReal.ofNat_ne_top
  have he := eLpNorm_norm_rpow (p := 4/3) (μ := ν) (truncated v n) (zero_lt_three : (0:ℝ) < 3)
  rw [hq] at he
  refine Eq.trans (eLpNorm_congr_norm_ae (.of_forall fun z => ?_)) he
  rw [cubicTest_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (by positivity),(by norm_num : (3:ℝ) = ((3:ℕ):ℝ)),Real.rpow_natCast]
  ring

theorem cubicTest_pairing (hv : Measurable v) (n : ℕ) (z : I × X) :
    ‖truncated v n z‖ ^ 4 ≤ (v z * conj (cubicTest v n z)).re := by
  have he : v z * conj (cubicTest v n z) =
      ((‖truncated v n z‖ ^ 2 : ℝ) : ℂ) * (v z * conj (truncated v n z)) := by
    rw [cubicTest_apply,map_mul,Complex.conj_ofReal]
    ring
  rw [he,Complex.re_ofReal_mul]
  nlinarith [mul_le_mul_of_nonneg_left (truncated_sq hv n z) (sq_nonneg ‖truncated v n z‖)]

variable [CompleteSpace H]

/-- The pairing of a realization with a test. -/
theorem test_pairing_le (S : Setting I μ ν U) (B : TwoInputs U E D) (hv : Realizes U h v)
    {G : I × X → ℂ} (hG : Test ν G) : Integrable (fun z => v z * conj (G z)) ν ∧
      ‖∫ z, v z * conj (G z) ∂ν‖ₑ ≤ ENNReal.ofReal
        (strichartzConstant * E ^ (1/2 : ℝ) * D ^ (1/4 : ℝ) * ‖h‖) * eLpNorm G (4/3) ν := by
  obtain ⟨A,J,T⟩ := hG
  obtain ⟨w,hw,-⟩ := adjoint_exists S T B.energy_nonneg B.energy
  obtain ⟨hi,he⟩ := hw h v hv
  refine ⟨hi,?_⟩
  have h₁ : ‖pairing ℂ h w‖ₑ ≤ ‖h‖ₑ * ‖w‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((norm_inner_le_norm w h).trans_eq (mul_comm _ _))
  rw [← he]
  refine (h₁.trans (mul_le_mul_right (adjoint_bound_enorm S B T hw) _)).trans_eq ?_
  rw [ENNReal.ofReal_mul (constant_nonneg B),ofReal_norm]
  ring

/-- Uniform bound of the truncated approximants. -/
theorem truncated_bound (S : Setting I μ ν U) (B : TwoInputs U E D) (hv : Realizes U h v)
    (n : ℕ) : eLpNorm (truncated v n) 4 ν ≤
      ENNReal.ofReal (strichartzConstant * E ^ (1/2 : ℝ) * D ^ (1/4 : ℝ) * ‖h‖) := by
  set K := ENNReal.ofReal (strichartzConstant * E ^ (1/2 : ℝ) * D ^ (1/4 : ℝ) * ‖h‖)
  have T := cubicTest_test S.toSlices B.energy hv n
  obtain ⟨hi,hb⟩ := test_pairing_le S B hv ⟨_,_,T⟩
  rw [cubicTest_norm] at hb
  have hf : eLpNorm (truncated v n) 4 ν ≠ ⊤ :=
    (simple_memLp ((SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).mp
      (truncated_memLp S.toSlices B.energy hv n)) four_ne_zero ENNReal.ofNat_ne_top).eLpNorm_ne_top
  have h₁ : eLpNorm (truncated v n) 4 ν ^ (4:ℝ) =
      ∫⁻ z, ENNReal.ofReal (‖truncated v n z‖ ^ 4) ∂ν := by
    rw [← ENNReal.ofReal_ofNat 4,finite_norm (by norm_num),← ENNReal.rpow_mul]
    norm_num
  have h₂ : eLpNorm (truncated v n) 4 ν ^ (4:ℝ) ≤ K * eLpNorm (truncated v n) 4 ν ^ (3:ℝ) := by
    refine le_trans ?_ hb
    rw [h₁]
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
      (cubicTest_pairing hv.1 n z)).trans ?_
    have hr : Integrable (fun z => (v z * conj (cubicTest v n z)).re) ν := hi.re
    rw [← ofReal_integral_eq_lintegral_ofReal hr (.of_forall fun z =>
      (by positivity : (0:ℝ) ≤ ‖truncated v n z‖ ^ 4).trans (cubicTest_pairing hv.1 n z)),
      ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (integral_re hi).trans_le (RCLike.re_le_norm _)
  rcases eq_or_ne (eLpNorm (truncated v n) 4 ν) 0 with h₀ | h₀
  · rw [h₀]
    exact zero_le
  · rw [(by norm_num : (4:ℝ) = 1+3),ENNReal.rpow_add _ _ h₀ hf,ENNReal.rpow_one] at h₂
    exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h₀) hf).ne'
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf).ne).mp h₂

/-- The joint `L⁴` bound of a realization. -/
theorem realization_bound (S : Setting I μ ν U) (B : TwoInputs U E D) (hv : Realizes U h v) :
    eLpNorm v 4 ν ≤
      ENNReal.ofReal (strichartzConstant * E ^ (1/2 : ℝ) * D ^ (1/4 : ℝ) * ‖h‖) := by
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (truncated v n).aestronglyMeasurable) v
    (.of_forall fun z => truncated_tendsto hv.1 z)).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb =>
    let ⟨n,hn⟩ := hb.exists
    hn.trans (truncated_bound S B hv n)

omit [CompleteSpace H] in
/-- Two realizations of one vector agree almost everywhere for the product measure. -/
theorem realization_unique (S : Slices I μ ν) {v' : I × X → ℂ} (hv : Realizes U h v)
    (hv' : Realizes U h v') : v =ᵐ[ν] v' := by
  have hm : MeasurableSet {z | v z ≠ v' z} := (measurableSet_eq_fun hv.1 hv'.1).compl
  have h₁ : ν {z | v z ≠ v' z} = 0 := by
    rw [← (S.section_integral hm).2]
    refine (lintegral_congr fun t => ?_).trans lintegral_zero
    exact ae_iff.mp ((hv.2 t).trans (hv'.2 t).symm)
  exact ae_iff.mpr h₁

omit [CompleteSpace H] in
theorem realization_add {k : H} {v' : I × X → ℂ} (hv : Realizes U h v) (hv' : Realizes U k v') :
    Realizes U (h+k) (v+v') := by
  refine ⟨hv.1.add hv'.1,fun t => ?_⟩
  rw [map_add]
  filter_upwards [hv.2 t,hv'.2 t,Lp.coeFn_add (U t h) (U t k)] with x h₁ h₂ h₃
  rw [h₃,Pi.add_apply,Pi.add_apply,h₁,h₂]

omit [CompleteSpace H] in
theorem realization_smul (c : ℂ) (hv : Realizes U h v) : Realizes U (c • h) (c • v) := by
  refine ⟨hv.1.const_smul c,fun t => ?_⟩
  rw [map_smul]
  filter_upwards [hv.2 t,Lp.coeFn_smul c (U t h)] with x h₁ h₂
  rw [h₂,Pi.smul_apply,Pi.smul_apply,h₁]

/-- The map of a vector to the class of its realizations. -/
theorem realization_map (S : Setting I μ ν U) (B : TwoInputs U E D) :
    ∃! L : H →ₗ[ℂ] Lp ℂ 4 ν, ∀ h v, Realizes U h v → (L h : I × X → ℂ) =ᵐ[ν] v := by
  choose v hv using S.joint
  have hm (h : H) : MemLp (v h) 4 ν :=
    ⟨(hv h).1.aestronglyMeasurable,(realization_bound S B (hv h)).trans_lt ENNReal.ofReal_lt_top⟩
  let L : H →ₗ[ℂ] Lp ℂ 4 ν :=
    { toFun h := (hm h).toLp (v h)
      map_add' h k := by
        rw [← MemLp.toLp_add]
        exact (MemLp.toLp_eq_toLp_iff _ _).mpr
          (realization_unique S.toSlices (hv (h+k)) (realization_add (hv h) (hv k)))
      map_smul' c h := by
        rw [RingHom.id_apply,← MemLp.toLp_const_smul]
        exact (MemLp.toLp_eq_toLp_iff _ _).mpr
          (realization_unique S.toSlices (hv (c • h)) (realization_smul c (hv h))) }
  have hL (h : H) (w : I × X → ℂ) (hw : Realizes U h w) : (L h : I × X → ℂ) =ᵐ[ν] w :=
    (hm h).coeFn_toLp.trans (realization_unique S.toSlices (hv h) hw)
  refine ⟨L,hL,fun L' hL' => LinearMap.ext fun h => Lp.ext ?_⟩
  exact (hL' h (v h) (hv h)).trans (hL h (v h) (hv h)).symm

/-- The `L⁴` estimate with varying slice measures. -/
theorem ttstar (S : Setting I μ ν U) (B : TwoInputs U E D) (hv : Realizes U h v) :
    MemLp v 4 ν ∧ (∀ᵐ t ∂timeMeasure I, sliceNorm μ v 4 t < ⊤) ∧
      eLpNorm v 4 ν = (∫⁻ t, sliceNorm μ v 4 t ^ (4:ℝ) ∂timeMeasure I) ^ (1/4 : ℝ) ∧
      eLpNorm v 4 ν ≤
        ENNReal.ofReal (strichartzConstant * E ^ (1/2 : ℝ) * D ^ (1/4 : ℝ) * ‖h‖) ∧
      (∀ t, eLpNorm (U t h) 4 (μ t) = sliceNorm μ v 4 t) ∧
      ∀ t, sliceNorm μ v 4 t < ⊤ → MemLp (U t h) 4 (μ t) := by
  have hb := realization_bound S B hv
  have hf : eLpNorm v 4 ν < ⊤ := hb.trans_lt ENNReal.ofReal_lt_top
  have hi := S.sliceNorm_integral (p := 4) (by norm_num) hv.1
  have hm := S.sliceNorm_aemeasurable (p := 4) (by norm_num) hv.1
  rw [ENNReal.ofReal_ofNat] at hi hm
  have hs (t : I) : eLpNorm (U t h) 4 (μ t) = sliceNorm μ v 4 t :=
    eLpNorm_congr_ae (hv.2 t).symm
  refine ⟨⟨hv.1.aestronglyMeasurable,hf⟩,?_,?_,hb,hs,
    fun t ht => ⟨Lp.aestronglyMeasurable _,(hs t).trans_lt ht⟩⟩
  · have hq : (∫⁻ t, sliceNorm μ v 4 t ^ (4:ℝ) ∂timeMeasure I) ≠ ⊤ := by
      rw [hi]
      exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.ne).ne
    filter_upwards [ae_lt_top' (hm.pow_const (4:ℝ)) hq] with t ht
    by_contra hc
    rw [not_lt,top_le_iff] at hc
    rw [hc,ENNReal.top_rpow_of_pos (by norm_num)] at ht
    exact lt_irrefl _ ht
  · rw [hi,← ENNReal.rpow_mul]
    norm_num

end Curvature.Strichartz.Abstract
