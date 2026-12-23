import Curvature.Calculus.MetricSpectrum
import Curvature.LeafHessian.Data
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparison of a family of metrics in a fixed global chart

The analytic part of `st:a25-leaf-inverse:geometry`. The logarithm of `g(t)(v,v)` has speed at most
`2n|k|`, so the integral of `n|k|` controls the quadratic form at time `s` by the one at time `0`.
The errors of `g⁻¹` and of `√det g g⁻¹` are read off in an orthonormal eigenbasis of `g`. The
speed is only integrated from above, so no measurability of `n|k|` in time is needed.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology
noncomputable section

namespace Curvature.LeafHessian
open GlobalChart (metric)
open Harmonic (X)
open LeafInverse (fluxError matrix_pos)
open MetricWeights (Comparable matrix)

local notation "I" => 𝓘(ℝ,X)

/-- The bound `d_*` for the integral of `n|k|`. -/
def timeTolerance (γ : ℝ) : ℝ := -Real.log (1 - γ/32) / 2

/-- The bound `η_*` for the size of the initial error. -/
def initialTolerance (K γ : ℝ) : ℝ := min 1 (γ / (32*K))

theorem timeTolerance_pos {γ : ℝ} (hγ : γ ∈ Ioo (0:ℝ) (1/10)) : 0 < timeTolerance γ := by
  have h : Real.log (1 - γ/32) < 0 := Real.log_neg (by linarith [hγ.2]) (by linarith [hγ.1])
  rw [timeTolerance]
  linarith

theorem initialTolerance_pos {K γ : ℝ} (hK : 1 ≤ K) (hγ : 0 < γ) : 0 < initialTolerance K γ :=
  lt_min one_pos (div_pos hγ (by linarith))

section Matrices
open scoped Matrix.Norms.L2Operator

/-- When the eigenvalues of `A` lie in `[1-b,1+b]` and `b ≤ 1/4`, the matrices `A⁻¹` and
`√det A A⁻¹` differ from the identity by at most `2b` and `5b`. -/
theorem matrix_errors {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) {b : ℝ} (h₀ : 0 ≤ b)
    (hb : b ≤ 1/4) (h : ∀ v : X, (1-b) * ‖v‖^2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ (1+b) * ‖v‖^2) :
    ‖euclideanOperator (A⁻¹ - 1)‖ ≤ 2*b ∧ ‖euclideanOperator (√A.det • A⁻¹ - 1)‖ ≤ 5*b := by
  let e := hA.isHermitian.eigenvectorBasis
  let l := hA.isHermitian.eigenvalues
  have he (i : Fin 3) : A *ᵥ (e i).ofLp = l i • (e i).ofLp :=
    hA.isHermitian.mulVec_eigenvectorBasis i
  have hl : ∀ i, l i ∈ Icc (1-b) (1+b) := (MetricSpectrum.quadratic_iff he _ _).mp h
  have hd : A.det = ∏ i, l i := (MetricSpectrum.determinant_norm he).1
  have hp (i : Fin 3) : 0 < l i := by linarith [(hl i).1]
  have hx (i : Fin 3) : (l i)⁻¹ ≤ 4/3 := by
    rw [inv_le_comm₀ (hp i) (by norm_num)]
    norm_num
    linarith [(hl i).1]
  have hi (i : Fin 3) : A⁻¹ *ᵥ (e i).ofLp = (l i)⁻¹ • (e i).ofLp := by
    have h₁ : l i • (A⁻¹ *ᵥ (e i).ofLp) = (e i).ofLp := by
      rw [← Matrix.mulVec_smul,← he,Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),Matrix.one_mulVec]
    exact (inv_smul_smul₀ (hp i).ne' _).symm.trans (congrArg ((l i)⁻¹ • ·) h₁)
  have key (i : Fin 3) {c δ : ℝ} (hc : |c - l i| ≤ δ) : |c * (l i)⁻¹ - 1| ≤ δ * (4/3) := by
    have h₁ : c * (l i)⁻¹ - 1 = (c - l i) * (l i)⁻¹ := by
      rw [sub_mul,mul_inv_cancel₀ (hp i).ne']
    rw [h₁,abs_mul,abs_of_pos (inv_pos.mpr (hp i))]
    exact mul_le_mul hc (hx i) (inv_pos.mpr (hp i)).le ((abs_nonneg _).trans hc)
  have h₁ (i : Fin 3) : |1 - l i| ≤ b := abs_le.mpr ⟨by linarith [(hl i).2],by linarith [(hl i).1]⟩
  have hρ : |√A.det - 1| ≤ 2*b := by
    have h₂ : (1-b)^3 ≤ A.det := by
      have h₃ := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin 3 => 1-b) (g := l)
        (fun i _ => by linarith) fun i _ => (hl i).1
      rw [hd]
      simpa using h₃
    have h₃ : A.det ≤ (1+b)^3 := by
      have h₄ := Finset.prod_le_prod (s := Finset.univ) (f := l) (g := fun _ : Fin 3 => 1+b)
        (fun i _ => (hp i).le) fun i _ => (hl i).2
      rw [hd]
      simpa using h₄
    have h₄ : 1 - 2*b ≤ √A.det := Real.le_sqrt_of_sq_le <| h₂.trans' <| by
      nlinarith [mul_nonneg h₀ (show 0 ≤ 1 - b - b^2 by nlinarith)]
    have h₅ : √A.det ≤ 1 + 2*b := Real.sqrt_le_iff.mpr ⟨by linarith,h₃.trans <| by
      nlinarith [mul_nonneg h₀ (show 0 ≤ 1 + b - b^2 by nlinarith)]⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ (i : Fin 3) : (A⁻¹ - 1) *ᵥ (e i).ofLp = ((l i)⁻¹ - 1) • (e i).ofLp := by
    rw [Matrix.sub_mulVec,hi,Matrix.one_mulVec,sub_smul,one_smul]
  have h₃ (i : Fin 3) : (√A.det • A⁻¹ - 1) *ᵥ (e i).ofLp =
      (√A.det * (l i)⁻¹ - 1) • (e i).ofLp := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,hi,Matrix.one_mulVec,sub_smul,one_smul,smul_smul]
  constructor
  · refine (MetricSpectrum.determinant_norm h₂).2.trans_le (Finset.sup'_le _ _ fun i _ => ?_)
    have h₄ := key i (h₁ i)
    rw [one_mul] at h₄
    linarith
  · refine (MetricSpectrum.determinant_norm h₃).2.trans_le (Finset.sup'_le _ _ fun i _ => ?_)
    have h₄ := key i ((abs_sub_le (√A.det) 1 (l i)).trans (add_le_add hρ (h₁ i)))
    linarith

end Matrices

/-- A positive function whose derivative is at most `2a` times itself changes at most by the factor
`exp (2d)`, where `d` bounds the upper integral of `a`. -/
theorem exp_comparison {f f' a : ℝ → ℝ} {S s d : ℝ} (hs : s ∈ Icc 0 S) (hd₀ : 0 ≤ d)
    (hf : ∀ r ∈ Icc 0 S, HasDerivWithinAt f (f' r) (Icc 0 S) r) (hp : ∀ r ∈ Icc 0 S, 0 < f r)
    (hb : ∀ r ∈ Icc 0 S, |f' r| ≤ 2 * a r * f r)
    (hd : ∫⁻ r in Icc 0 s, ENNReal.ofReal (a r) ≤ ENNReal.ofReal d) :
    Real.exp (-(2*d)) * f 0 ≤ f s ∧ f s ≤ Real.exp (2*d) * f 0 := by
  have h₀ : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hs.1.trans hs.2⟩
  have hsub : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hs.2
  let L (r : ℝ) := Real.log (f r)
  have hc : ContinuousOn L (Icc 0 s) := fun r hr =>
    ((hf r (hsub hr)).continuousWithinAt.mono hsub).log (hp r (hsub hr)).ne'
  have hL (r : ℝ) (hr : r ∈ Ioo 0 s) : HasDerivAt L (f' r / f r) r :=
    ((hf r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))).log (hp r (hsub (Ioo_subset_Icc_self hr))).ne'
  have hi : ∫⁻ r in Ioc 0 s, ‖deriv L r‖ₑ ≤ ENNReal.ofReal (2*d) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    calc
      _ ≤ ∫⁻ r in Ioo 0 s, 2 * ENNReal.ofReal (a r) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        have hr' := hsub (Ioo_subset_Icc_self hr)
        rw [(hL r hr).deriv,← ofReal_norm,Real.norm_eq_abs,abs_div,abs_of_pos (hp r hr'),
          ← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hp r hr')).mpr (hb r hr'))
      _ = 2 * ∫⁻ r in Ioo 0 s, ENNReal.ofReal (a r) := lintegral_const_mul' _ _ (by simp)
      _ ≤ 2 * ENNReal.ofReal d := by
        gcongr
        exact (lintegral_mono_set Ioo_subset_Icc_self).trans hd
      _ = _ := by rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  have hint : IntervalIntegrable (deriv L) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
      ⟨(measurable_deriv L).aestronglyMeasurable,hi.trans_lt ENNReal.ofReal_lt_top⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc
    (fun r hr => (hL r hr).differentiableAt.hasDerivAt) hint
  have hn : |L s - L 0| ≤ 2*d := by
    rw [← he,intervalIntegral.integral_of_le hs.1,← Real.norm_eq_abs,
      ← ENNReal.ofReal_le_ofReal_iff (by linarith),ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm _).trans hi
  obtain ⟨h₁,h₂⟩ := abs_le.mp hn
  have e₀ : f 0 = Real.exp (L 0) := (Real.exp_log (hp 0 h₀)).symm
  have e₁ : f s = Real.exp (L s) := (Real.exp_log (hp s hs)).symm
  rw [e₀,e₁,← Real.exp_add,← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩

/-- An essential bound for a continuous operator field holds everywhere. -/
theorem bound_everywhere {F : X → X →L[ℝ] X} (hF : Continuous F) {c : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm F ⊤ volume ≤ ENNReal.ofReal c) (y : X) : ‖F y‖ ≤ c := by
  have h₁ : ∀ᵐ y ∂(volume : Measure X), ‖F y‖ ≤ c := by
    filter_upwards [ae_le_eLpNormEssSup (μ := (volume : Measure X)) (f := F)] with y hy
    rw [← eLpNorm_exponent_top,← ofReal_norm] at hy
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp (hy.trans h)
  have h₂ := Measure.dense_of_ae h₁ y
  rwa [(isClosed_le hF.norm continuous_const).closure_eq] at h₂

section Family
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] (z : Diffeomorph I I M X ∞)

/-- The error `g - I` of the metric in the chart, as an operator on `ℝ³`. -/
def metricError (g : BilinearField I M) (y : X) : X →L[ℝ] X :=
  euclideanOperator (matrix (metric g z) y - 1)

theorem quadratic_error (g : BilinearField I M) (y v : X) :
    |metric g z y v v - ‖v‖^2| ≤ ‖metricError z g y‖ * ‖v‖^2 := by
  have h : metric g z y v v - ‖v‖^2 = inner ℝ v (metricError z g y v) := by
    change _ = inner ℝ v ((matrix (metric g z) y - 1).toEuclideanLin v)
    rw [← matrix_form_inner,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,
      MetricWeights.quadratic,EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct,sq]
  rw [h]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ‖v‖ * (‖metricError z g y‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

variable [IsManifold I ∞ M]

theorem metricError_continuous {g : BilinearField I M} (hg : IsRiemannian I g) :
    Continuous (metricError z g) :=
  ReferenceLapse.operator_continuous fun i j =>
    (MetricWeights.matrix_continuous (GlobalChart.riemannian z hg) i j).sub continuous_const

/-- A family of metrics on `[0,S]` with `∂ₜg = -2nk` and `|n k(v,v)| ≤ a g(v,v)`. When the initial
error is at most `Kη` with `η ≤ η_*` and the integral of `a` over `[0,s]` is at most `d_*`, the
metric at time `s` is comparable to the Euclidean one with small errors. -/
theorem family_comparison {G k : ℝ → BilinearField I M} {n a : ℝ → M → ℝ} {S s K γ η : ℝ}
    (hK : 1 ≤ K) (hγ : γ ∈ Ioo (0:ℝ) (1/10)) (hs : s ∈ Icc 0 S) (hη : η ≤ initialTolerance K γ)
    (hG : ∀ r ∈ Icc 0 S, IsRiemannian I (G r))
    (hd : ∀ r ∈ Icc 0 S, ∀ (x : M) (v : TangentSpace I x),
      HasDerivWithinAt (fun t => G t x v v) (-2 * n r x * k r x v v) (Icc 0 S) r)
    (hk : ∀ r ∈ Icc 0 S, ∀ (x : M) (v : TangentSpace I x), |n r x * k r x v v| ≤ a r x * G r x v v)
    (hi : eLpNorm (metricError z (G 0)) ⊤ volume ≤ ENNReal.ofReal (K * η))
    (hD : ⨆ x, ∫⁻ r in Icc 0 s, ENNReal.ofReal (a r x) ≤ ENNReal.ofReal (timeTolerance γ)) :
    Comparable (metric (G s) z) 2 ∧
      eLpNorm (fluxError z (G s)) ⊤ volume + eLpNorm (inverseError z (G s)) ⊤ volume ≤
        ENNReal.ofReal γ := by
  have h₀ : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hs.1.trans hs.2⟩
  have hT := (timeTolerance_pos hγ).le
  obtain ⟨hγ₀,hγ₁⟩ := hγ
  obtain ⟨b,rfl⟩ : ∃ b, γ = 8*b := ⟨γ/8,by ring⟩
  have hb₀ : 0 < b := by linarith
  have hb₁ : b < 1/80 := by linarith
  have hKη : K * η ≤ b/4 := by
    have h₁ : η ≤ 8*b/(32*K) := hη.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h₁
    linarith
  have hpos : 0 < 1 - b/4 := by linarith
  have hexp : Real.exp (-(2*timeTolerance (8*b))) = 1 - b/4 := by
    rw [timeTolerance,show -(2 * (-Real.log (1 - 8*b/32) / 2)) = Real.log (1 - b/4) by ring_nf,
      Real.exp_log hpos]
  have hexp' : Real.exp (2*timeTolerance (8*b)) = (1 - b/4)⁻¹ := by
    rw [← hexp,← Real.exp_neg,neg_neg]
  have hq (y v : X) : (1-b) * ‖v‖^2 ≤ metric (G s) z y v v ∧
      metric (G s) z y v v ≤ (1+b) * ‖v‖^2 := by
    by_cases hv : v = 0
    · have h₁ : metric (G s) z y v v = 0 := by
        rw [hv]
        exact map_zero _
      rw [h₁,hv]
      simp
    have h₁ : ‖metricError z (G 0) y‖ ≤ b/4 :=
      bound_everywhere (metricError_continuous z (hG 0 h₀)) (by linarith)
        (hi.trans (ENNReal.ofReal_le_ofReal hKη)) y
    obtain ⟨h₂,h₃⟩ := abs_le.mp ((quadratic_error z (G 0) y v).trans
      (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)))
    let x := z.symm y
    let w : TangentSpace I x := mfderiv I I z.symm y v
    obtain ⟨h₄,h₅⟩ := exp_comparison (f := fun r => metric (G r) z y v v)
      (f' := fun r => -2 * n r x * k r x w w) (a := fun r => a r x) hs hT
      (fun r hr => hd r hr x w)
      (fun r hr => (GlobalChart.riemannian z (hG r hr)).positive y v hv)
      (fun r hr => by
        have h₆ : |n r x * k r x w w| ≤ a r x * metric (G r) z y v v := hk r hr x w
        rw [show -2 * n r x * k r x w w = -(2 * (n r x * k r x w w)) by ring,abs_neg,abs_mul,
          abs_of_pos two_pos,mul_assoc]
        exact mul_le_mul_of_nonneg_left h₆ zero_le_two)
      ((le_iSup (fun x => ∫⁻ r in Icc 0 s, ENNReal.ofReal (a r x)) x).trans hD)
    rw [hexp] at h₄
    rw [hexp',inv_mul_eq_div,le_div_iff₀ hpos] at h₅
    have hv₂ : 0 ≤ ‖v‖^2 := sq_nonneg _
    constructor
    · refine le_trans ?_ h₄
      have h₆ := mul_le_mul_of_nonneg_left (show (1-b/4) * ‖v‖^2 ≤ metric (G 0) z y v v by linarith)
        hpos.le
      refine le_trans ?_ h₆
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hv₂
    · refine le_of_mul_le_mul_right (h₅.trans ?_) hpos
      have h₆ : metric (G 0) z y v v ≤ (1+b/4) * ‖v‖^2 := by linarith
      refine h₆.trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hv₂
  have hm (y : X) := matrix_errors (matrix_pos z (hG s hs) y) hb₀.le (by linarith) fun v => by
    rw [MetricWeights.quadratic]
    exact hq y v
  have h₁ : eLpNorm (fluxError z (G s)) ⊤ volume ≤ ENNReal.ofReal (5*b) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall fun y => (hm y).2)
  have h₂ : eLpNorm (inverseError z (G s)) ⊤ volume ≤ ENNReal.ofReal (2*b) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall fun y => (hm y).1)
  refine ⟨fun y v => ⟨?_,?_⟩,(add_le_add h₁ h₂).trans ?_⟩
  · nlinarith [(hq y v).1,sq_nonneg ‖v‖]
  · nlinarith [(hq y v).2,sq_nonneg ‖v‖]
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end Family

end Curvature.LeafHessian
