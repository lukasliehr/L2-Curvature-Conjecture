import Curvature.Analysis.Elementary.Norms
import Curvature.Coulomb.Restart.Hessian
import Curvature.Coulomb.Window.Approximation
import Curvature.Sequence.InitialHierarchy

/-!
# Bochner bound for the Hessian

Lemma `st:coulomb-restart:bochner-lemma`. The Ricci term of a test is at most
`K‖dφ‖₄² ≤ C^{3/2} K ‖dφ‖₂^{1/2} ‖∇²φ‖₂^{3/2}` by (K), interpolation and (S). The numerical
inequality passes to the closure `X_g(ℝ)`, and a square identity absorbs the Hessian. No
completeness of the slice is needed.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Atlas (coefficients constantField)
open Chart (gram)

local notation "I" => 𝓘(ℝ, X)

section Numbers

/-- Absorption of the power `X^{3/2}`, with the exact constant. -/
theorem absorb_hessian {x d z m : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hz : 0 ≤ z) (hm : 0 ≤ m)
    (h : x ^ 2 ≤ d ^ 2 + m * z ^ (1/2:ℝ) * x ^ (3/2:ℝ)) :
    x ≤ √2 * d + 3 * √3 / 4 * m ^ 2 * z := by
  have ex : x ^ (3/2:ℝ) = √x ^ 3 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hx]
    norm_num
  have ez : z ^ (1/2:ℝ) = √z := (Real.sqrt_eq_rpow z).symm
  have hb := Real.sqrt_nonneg x
  have ha : 0 ≤ m * √z := mul_nonneg hm (Real.sqrt_nonneg z)
  have hs : √x ^ 2 = x := Real.sq_sqrt hx
  have hs' : √z ^ 2 = z := Real.sq_sqrt hz
  rw [ex,ez] at h
  have h₂ : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₃ : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq : 0 ≤ (√x - 3 * (m * √z) / 2) ^ 2 *
      (√x ^ 2 + √x * (m * √z) + 3 * (m * √z) ^ 2 / 4) := by positivity
  have hk : x ^ 2 ≤ 2 * d ^ 2 + 27/16 * (m * √z) ^ 4 := by
    have hx₂ : x ^ 2 = √x ^ 4 := by linear_combination (-x - √x ^ 2) * hs
    rw [hx₂] at h ⊢
    nlinarith only [h,hq]
  refine le_of_sq_le_sq (hk.trans ?_) (by positivity)
  have he : (m * √z) ^ 2 = m ^ 2 * z := by rw [mul_pow,hs']
  have hc : (√2 * d + 3 * √3 / 4 * m ^ 2 * z) ^ 2 =
      2 * d ^ 2 + 27/16 * (m * √z) ^ 4 + 2 * (√2 * d) * (3 * √3 / 4 * m ^ 2 * z) := by
    have h₄ : (m * √z) ^ 4 = (m ^ 2 * z) ^ 2 := by rw [← he]; ring
    rw [h₄]
    linear_combination d ^ 2 * h₂ + 9/16 * (m ^ 2 * z) ^ 2 * h₃
  rw [hc]
  exact le_add_of_nonneg_right (by positivity)

end Numbers

section Sizes

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {i : ℕ} {p : ℝ≥0∞}

/-- The reverse triangle inequality for extended lengths. -/
theorem length_triangle {U W : Field M V i} (hp : 1 ≤ p)
    (hW : AEStronglyMeasurable (length hg W) (volumeMeasure hg))
    (hd : AEStronglyMeasurable (length hg (U - W)) (volumeMeasure hg)) :
    eLpNorm (length hg U) p (volumeMeasure hg) ≤
      eLpNorm (length hg W) p (volumeMeasure hg) +
        eLpNorm (length hg (U - W)) p (volumeMeasure hg) := by
  refine (eLpNorm_mono_real fun x => ?_).trans (eLpNorm_add_le hW hd hp)
  rw [Real.norm_of_nonneg (length_nonneg hg U x)]
  have h := length_add_le hg W (U - W) x
  rwa [add_sub_cancel] at h

theorem Mem.sub {U W : Field M V i} (hU : Mem hg p U) (hW : Mem hg p W) :
    Mem hg p (U - W) where
  borel χ hχ J := (hU.borel χ hχ J).sub (hW.borel χ hχ J)
  finite := by
    refine lt_of_le_of_lt (eLpNorm_mono_real fun x => ?_)
      (hU.memLp.add hW.memLp).2
    rw [Real.norm_of_nonneg (length_nonneg hg _ x)]
    exact length_sub_le hg U W x

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
/-- The trace by the inverse matrix in any chart. -/
theorem traceForm_entries (hg : IsRiemannian I g) {χ : OpenPartialHomeomorph M X}
    (hχ : χ ∈ maximalAtlas I ∞ M) (G : Field M V 2) {y : X} (hy : y ∈ χ.target) :
    traceForm hg G (χ.symm y) = ∑ j, ∑ k,
      (gram (coefficients χ g y) axes)⁻¹ j k • entry χ G ![j,k] y := by
  let e := Atlas.differential hχ (χ.map_target hy)
  let b : Basis (Fin 3) ℝ (TangentSpace I (χ.symm y)) := axes.map e.symm.toLinearEquiv
  have hb (k : Fin 3) : b k = constantField χ (axes k) (χ.symm y) := by
    rw [Basis.map_apply]
    exact (DFunLike.congr_fun (ContinuousLinearMap.inverse_equiv e) (axes k)).symm
  have hG : LinearMap.BilinForm.toMatrix b (g (χ.symm y)).toBilinForm =
      gram (coefficients χ g y) axes := by
    ext k l
    rw [LinearMap.BilinForm.toMatrix_apply,Chart.gram_apply,hb,hb,
      constantField_symm hχ hy,constantField_symm hχ hy]
    rfl
  rw [traceForm,Sequence.Bundle.trace_contract hg b,hG,sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply,Sequence.Bundle.firstTwo_apply,entry]
  refine congrArg (_ • ·) (congrArg (G (χ.symm y)) (funext fun l => ?_))
  fin_cases l
  · exact hb j
  · exact hb k

theorem Mem.trace_measurable {G : Field M V 2} (hG : Mem hg p G) :
    AEStronglyMeasurable (traceForm hg G) (volumeMeasure hg) := by
  refine measurable_of_charts hg fun χ hχ => ?_
  have hm : AEStronglyMeasurable (fun y => ∑ j, ∑ k,
      (gram (coefficients χ g y) axes)⁻¹ j k • entry χ G ![j,k] y) (volume.restrict χ.target) :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => Finset.aestronglyMeasurable_fun_sum _
      fun k _ => ((inverse_entry hg hχ j k).aestronglyMeasurable
        χ.open_target.measurableSet).smul (hG.borel χ hχ _)
  exact hm.congr ((ae_restrict_mem χ.open_target.measurableSet).mono fun y hy =>
    (traceForm_entries hg hχ G hy).symm)

/-- The trace is bounded by the full tensor in every norm. -/
theorem trace_norm (hg : IsRiemannian I g) (p : ℝ≥0∞) (G : Field M V 2) :
    eLpNorm (traceForm hg G) p (volumeMeasure hg) ≤
      ENNReal.ofReal √3 * eLpNorm (length hg G) p (volumeMeasure hg) :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
    rw [Real.norm_of_nonneg (length_nonneg hg G x)]
    exact trace_length hg G x) p

theorem Mem.trace {G : Field M V 2} (hG : Mem hg p G) :
    MemLp (traceForm hg G) p (volumeMeasure hg) :=
  ⟨hG.trace_measurable,(trace_norm hg p G).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.finite)⟩

/-- Norms converge when the differences do. -/
theorem size_tendsto (hp : 1 ≤ p) {U : Field M V i} {W : ℕ → Field M V i} (hU : Mem hg p U)
    (hW : ∀ n, Mem hg p (W n)) (hd : ∀ n, Mem hg p (U - W n))
    (ht : Tendsto (fun n => eLpNorm (length hg (U - W n)) p (volumeMeasure hg)) atTop (𝓝 0)) :
    Tendsto (fun n => size hg p (W n)) atTop (𝓝 (size hg p U)) := by
  have hr : Tendsto (fun n => size hg p (U - W n)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hr)
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hW n).finite.ne,(hd n).finite.ne⟩)
    (length_triangle hp (hW n).memLp.1 (hd n).memLp.1)
  have hs : length hg (W n - U) = length hg (U - W n) := funext (length_sub_comm hg _ _)
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hU.finite.ne,(hd n).finite.ne⟩)
    (hs ▸ length_triangle (hg := hg) hp hU.memLp.1 (hs ▸ (hd n).memLp.1) :
      eLpNorm (length hg (W n)) p (volumeMeasure hg) ≤ _ + eLpNorm (length hg (U - W n)) p _)
  rw [ENNReal.toReal_add (hW n).finite.ne (hd n).finite.ne] at h₁
  rw [ENNReal.toReal_add hU.finite.ne (hd n).finite.ne] at h₂
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> simp only [size] <;> linarith only [h₁,h₂]

end Sizes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g} {C K : ℝ}

/-- The Ricci term of a test, by (K), interpolation and (S) for the differential. -/
theorem ricci_test (hS : IsSobolev hg C) (hK : 0 ≤ K) (hR : IsRicci hg K) (φ : Tests M ℝ) :
    |∫ x, hg.ricciValue x (gradient I g φ.val x) (gradient I g φ.val x) ∂volumeMeasure hg| ≤
      C ^ (3/2:ℝ) * K * size hg 2 (differential φ.val) ^ (1/2:ℝ) *
        size hg 2 (cov hg.toSmoothMetric (differential φ.val)) ^ (3/2:ℝ) := by
  let μ := volumeMeasure hg
  let R := Green.LogLapse.R hg
  let z := length hg (differential φ.val)
  have ht := test_mem hg φ
  have hd : Smooth (differential φ.val) := by
    rw [← differential_eq hg.toSmoothMetric (Tests.smooth φ)]
    exact (smooth_function.mpr (Tests.smooth φ)).derivative hg.toSmoothMetric
  have hc : HasCompact (differential φ.val) := by
    refine ⟨tsupport φ.val,Tests.compact φ,fun x hx => ?_⟩
    have he := notMem_tsupport_iff_eventuallyEq.mp hx
    have hz' : mvfderiv I φ.val x = 0 :=
      (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, ℝ))).trans (mvfderiv_const («I» := I) (0 : ℝ))
    ext v
    rw [differential_apply,hz']
    rfl
  have h₂ : MemLp z 2 μ := ht.differential.memLp
  have h₆ : MemLp z 6 μ := by
    obtain ⟨L,hL,hz⟩ := hc
    exact (hd.mem hg hL hz 6).memLp
  have hR₂ : MemLp R 2 μ := by
    refine ⟨(hg.continuous_tensorNorm_regular
      (Sequence.InitialHierarchy.ricci_regular hg 0).coarea).aestronglyMeasurable,?_⟩
    have h : eLpNorm R 2 μ ≤ ENNReal.ofReal K := by
      have h' := hR
      rw [IsRicci,Harmonic.ricciSize,Measure.restrict_univ] at h'
      exact h'
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hRK : (eLpNorm R 2 μ).toReal ≤ K := by
    have h' := hR
    rw [IsRicci,Harmonic.ricciSize,Measure.restrict_univ] at h'
    exact ENNReal.toReal_le_of_le_ofReal hK h'
  obtain ⟨h₄,b₄⟩ := FiniteBochner.six_interpolation (p := 4) (θ := 1/4)
    ⟨by norm_num,by norm_num⟩ (by norm_num) h₂ h₆
  have hc₄ : (4:ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul,show (4:ℝ≥0∞) = 2 * 2 by norm_num,ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc,ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]
  have e₄ : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  rw [e₄] at h₄ b₄
  obtain ⟨hz₂,bz⟩ := FiniteBochner.bochner_holder (b := fun p : ℝ × ℝ => p.1 * p.2) continuous_mul
    hc₄ h₄ h₄ (.of_forall fun x => (norm_mul _ _).le)
  obtain ⟨h₁,b₁⟩ := FiniteBochner.bochner_holder (r := 1) (b := fun p : ℝ × ℝ => p.1 * p.2)
    continuous_mul (by rw [inv_one,ENNReal.inv_two_add_inv_two]) hR₂ hz₂
    (.of_forall fun x => (norm_mul _ _).le)
  have hi := memLp_one_iff_integrable.mp h₁
  have hp (x : M) : |hg.ricciValue x (gradient I g φ.val x) (gradient I g φ.val x)| ≤
      R x * (z x * z x) := by
    have h := Green.LogLapse.ricci_bound hg φ.val x
    rwa [← length_differential_sq,sq] at h
  have h₀ : |∫ x, hg.ricciValue x (gradient I g φ.val x) (gradient I g φ.val x) ∂μ| ≤
      (eLpNorm (fun x => R x * (z x * z x)) 1 μ).toReal := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi (.of_forall hp)).trans ?_
    rw [eLpNorm_one_eq_lintegral_enorm,← integral_norm_eq_lintegral_enorm hi.1]
    exact integral_mono hi hi.norm fun x => le_abs_self _
  have hs : size hg 6 (differential φ.val) ≤
      C * size hg 2 (cov hg.toSmoothMetric (differential φ.val)) := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht.hessian.finite.ne)
      (hd.sobolev_compact hg hS hc)
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hS.1] at h
  have z₀ : 0 ≤ size hg 2 (differential φ.val) := ENNReal.toReal_nonneg
  have z₆ : 0 ≤ size hg 6 (differential φ.val) := ENNReal.toReal_nonneg
  have x₀ : 0 ≤ size hg 2 (cov hg.toSmoothMetric (differential φ.val)) := ENNReal.toReal_nonneg
  have hq : (eLpNorm z 4 μ).toReal * (eLpNorm z 4 μ).toReal ≤
      size hg 2 (differential φ.val) ^ (1/2:ℝ) *
        (C * size hg 2 (cov hg.toSmoothMetric (differential φ.val))) ^ (3/2:ℝ) := by
    refine (mul_self_le_mul_self ENNReal.toReal_nonneg b₄).trans ?_
    change (size hg 2 (differential φ.val) ^ (1/4:ℝ) *
      size hg 6 (differential φ.val) ^ (1-1/4:ℝ)) * (size hg 2 (differential φ.val) ^ (1/4:ℝ) *
        size hg 6 (differential φ.val) ^ (1-1/4:ℝ)) ≤ _
    rw [mul_mul_mul_comm,← Real.rpow_add_of_nonneg z₀ (by norm_num) (by norm_num),
      ← Real.rpow_add_of_nonneg z₆ (by norm_num) (by norm_num),
      show (1/4+1/4:ℝ) = 1/2 by norm_num,show (1-1/4+(1-1/4):ℝ) = 3/2 by norm_num]
    gcongr
  refine h₀.trans (b₁.trans ?_)
  calc
    _ ≤ K * (size hg 2 (differential φ.val) ^ (1/2:ℝ) *
        (C * size hg 2 (cov hg.toSmoothMetric (differential φ.val))) ^ (3/2:ℝ)) :=
      mul_le_mul hRK (bz.trans hq) ENNReal.toReal_nonneg hK
    _ = _ := by
      rw [Real.mul_rpow hS.1 x₀]
      ring

/-- Convergence in norm of functions, in real form. -/
theorem norm_tendsto {α V : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup V]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : α → V} {u : ℕ → α → V} (hf : MemLp f p μ)
    (hu : ∀ n, MemLp (u n) p μ) (ht : Tendsto (fun n => eLpNorm (f - u n) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => (eLpNorm (u n) p μ).toReal) atTop (𝓝 (eLpNorm f p μ).toReal) := by
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  have h : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hf.toLp f)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu f hf).mpr
      (ht.congr fun n => eLpNorm_sub_comm f (u n) p μ)
  simpa only [Lp.norm_toLp] using h.norm

/-- **Lemma `st:coulomb-restart:bochner-lemma`.** The trace of the Hessian is square
integrable, and both inequalities hold with the displayed constants. -/
theorem bochner_bound (hS : IsSobolev hg C) (hK : 0 ≤ K) (hR : IsRicci hg K)
    {v : M → ℝ} {w : Field M ℝ 1} {h : Field M ℝ 2} (hv : IsX hg v w h) :
    MemLp (traceForm hg h) 2 (volumeMeasure hg) ∧
    size hg 2 h ^ 2 ≤ (eLpNorm (traceForm hg h) 2 (volumeMeasure hg)).toReal ^ 2 +
      C ^ (3/2:ℝ) * K * size hg 2 w ^ (1/2:ℝ) * size hg 2 h ^ (3/2:ℝ) ∧
    size hg 2 h ≤ √2 * (eLpNorm (traceForm hg h) 2 (volumeMeasure hg)).toReal +
      3 * √3 / 4 * C ^ 3 * K ^ 2 * size hg 2 w := by
  obtain ⟨φ,hφ⟩ := hv.approx
  have hm (n : ℕ) := test_mem hg (φ n)
  have h₁ : Tendsto (fun n => eLpNorm (length hg (w - differential (φ n).val)) 2
      (volumeMeasure hg)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ (fun _ => zero_le)
      fun n => le_add_right le_add_self
  have h₂ : Tendsto (fun n => eLpNorm (length hg (h - cov hg.toSmoothMetric
      (differential (φ n).val))) 2 (volumeMeasure hg)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφ (fun _ => zero_le)
      fun n => le_add_self
  have hz := size_tendsto one_le_two hv.differential (fun n => (hm n).differential)
    (fun n => hv.differential.sub (hm n).differential) h₁
  have hx := size_tendsto one_le_two hv.hessian (fun n => (hm n).hessian)
    (fun n => hv.hessian.sub (hm n).hessian) h₂
  have h₃ : Tendsto (fun n => eLpNorm (traceForm hg h - laplacian hg (φ n).val) 2
      (volumeMeasure hg)) atTop (𝓝 0) := by
    have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal √3) h₂
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
      fun n => ?_
    refine le_trans (le_of_eq ?_) (trace_norm hg 2 (h - cov hg.toSmoothMetric
      (differential (φ n).val)))
    exact congrArg (eLpNorm · 2 _) (funext fun x => (traceForm_sub hg h _ x).symm)
  have hd := norm_tendsto one_le_two hv.hessian.trace (fun n => (hm n).hessian.trace) h₃
  have hb (n : ℕ) : size hg 2 (cov hg.toSmoothMetric (differential (φ n).val)) ^ 2 ≤
      (eLpNorm (laplacian hg (φ n).val) 2 (volumeMeasure hg)).toReal ^ 2 +
        C ^ (3/2:ℝ) * K * size hg 2 (differential (φ n).val) ^ (1/2:ℝ) *
          size hg 2 (cov hg.toSmoothMetric (differential (φ n).val)) ^ (3/2:ℝ) := by
    have hsq {f : M → ℝ} (hf : MemLp f 2 (volumeMeasure hg)) :
        (eLpNorm f 2 (volumeMeasure hg)).toReal ^ 2 = ∫ x, f x ^ 2 ∂volumeMeasure hg := by
      rw [← Lp.norm_toLp f hf,← real_inner_self_eq_norm_sq,L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
      exact (sq (f x)).symm
    have hi := (bochner_test hg (φ n)).2
    have hr := ricci_test hS hK hR (φ n)
    have ht : (eLpNorm (laplacian hg (φ n).val) 2 (volumeMeasure hg)).toReal ^ 2 =
        ∫ x, laplacian hg (φ n).val x ^ 2 ∂volumeMeasure hg := hsq (hm n).hessian.trace
    have hs : size hg 2 (cov hg.toSmoothMetric (differential (φ n).val)) ^ 2 =
        ∫ x, length hg (cov hg.toSmoothMetric (differential (φ n).val)) x ^ 2
          ∂volumeMeasure hg := hsq (hm n).hessian.memLp
    rw [hs,ht,hi]
    linarith only [(abs_le.mp hr).1]
  have hl := le_of_tendsto_of_tendsto' (hx.pow 2) ((hd.pow 2).add
    (((hz.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 1/2))).const_mul (C ^ (3/2:ℝ) * K)).mul
      (hx.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 3/2))))) hb
  refine ⟨hv.hessian.trace,hl,?_⟩
  have hc : (C ^ (3/2:ℝ) * K) ^ 2 = C ^ 3 * K ^ 2 := by
    rw [mul_pow,← Real.rpow_natCast (C ^ (3/2:ℝ)),← Real.rpow_mul hS.1]
    norm_num
  have h' := absorb_hessian (x := size hg 2 h) (z := size hg 2 w)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (Real.rpow_nonneg hS.1 _) hK) hl
  rw [hc] at h'
  refine h'.trans_eq ?_
  ring

end Curvature.Coulomb
