import Curvature.Cartan.Remainder.Norms
import Curvature.Cartan.Remainder.TestingLimits
import Curvature.Green.InverseIndicator

/-!
# The Poisson equation on superlevel sets

Lemma `st:round5-TE:weak-endpoint`. A smooth Riemannian three-manifold has a global chart onto `ℝ³`
with `I/2 ≤ g ≤ 2I`, and the entries of `D_xg` are square integrable for the Lebesgue measure. For
`Δw = div(F♯) + G` with `w ∈ L²`, `F ∈ L^{3/2}`, `G ∈ L¹` the weak `L³` norm of `w` is bounded by
the norms of `F` and `G`. The equation is paired with the Green inverse of the indicator of
`{±w > λ}`. The constant is a function of the constant `C_I` of the gradient estimate.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cartan.Remainder

open GlobalChart (sobolevFactor)
open Green (Covector SmoothCovector WeakDifferential covectorLength indicatorSource
  indicatorSource_ae inverse pair)
open Harmonic (X laplacian volumeMeasure)
open Hilbert.ManifoldEnergy (SobolevBound covector)
open LeafInverse (pair_abs_le)
open MetricWeights (Comparable)
open ReferenceLapse (N N_le N_nonneg eLpNorm_eq integral_mul_le)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {g : BilinearField I M}

/-- The gradient estimate that is assumed in the lemma. For every real `v ∈ L⁶` with weak
differential `q ∈ L²` and `-Δv = f ∈ L^{6/5} ∩ L^{3/2}` in distributions, `‖q‖₃ ≤ C‖f‖_{3/2}`. -/
def GradientBound (hg : IsRiemannian I g) (C : ℝ) : Prop :=
  ∀ (v : M → ℝ) (q : Covector M), WeakDifferential hg univ v q → MemLp v 6 (volumeMeasure hg) →
    MemLp (covectorLength g q) 2 (volumeMeasure hg) → ∀ f : M → ℝ,
    MemLp f (6/5) (volumeMeasure hg) → MemLp f (3/2) (volumeMeasure hg) →
    (∀ φ : M → ℝ, Green.Test univ ∞ φ → ∫ x, pair g q (mvfderiv I φ) x ∂volumeMeasure hg =
      ∫ x, f x * φ x ∂volumeMeasure hg) →
    eLpNorm (covectorLength g q) 3 (volumeMeasure hg) ≤
      ENNReal.ofReal C * eLpNorm f (3/2) (volumeMeasure hg)

variable (c : Diffeomorph I I M X ∞) {hg : IsRiemannian I g} {Λ S C : ℝ} {w : M → ℝ}
  {F : Covector M} {G : M → ℝ}

local notation "ν" => volumeMeasure hg

/-- The indicator of a set of finite volume in `L^p`. -/
theorem indicator_norm {E : Set M} (hE : NullMeasurableSet E ν) {p : ℝ≥0∞} (h₀ : p ≠ 0)
    (ht : p ≠ ⊤) : eLpNorm (E.indicator fun _ => (1:ℝ)) p ν = ν E ^ (1 / p.toReal) := by
  rw [eLpNorm_indicator_const₀ hE h₀ ht,enorm_one,one_mul]

/-- **The integral of `w` over a set of finite volume.** -/
theorem set_integral_le [T2Space M] (h : SobolevBound hg S) (hI : GradientBound hg C) (hΛ : 1 ≤ Λ)
    (hc : Comparable (GlobalChart.metric g c) Λ)
    (hD : MemLp (fun y => ‖fderiv ℝ (coordinateForm g c) y‖) 2 volume)
    (hw : ContMDiff I ℝ₀ ∞ w) (hF : SmoothCovector F) (hG : Continuous G)
    (he : ∀ x, laplacian hg w x = Green.delta hg F x + G x) (w₂ : MemLp w 2 ν)
    (F₂ : MemLp (covectorLength g F) (3/2) ν) (G₁ : MemLp G 1 ν) {E : Set M}
    (hE : MeasurableSet E) (hm : ν E < ⊤) :
    |∫ x in E, w x ∂ν| ≤ (max C 0 * N ν (3/2) (covectorLength g F) + 3/2 * S ^ 2 * N ν 1 G) *
      (ν).real E ^ (2/3:ℝ) := by
  have hE₀ := hE.nullMeasurableSet (μ := ν)
  let s := indicatorSource hE₀ hm
  have hs : ⇑s =ᵐ[ν] E.indicator fun _ => (1:ℝ) := indicatorSource_ae hE₀ hm
  have hp (p : ℝ≥0∞) : MemLp (E.indicator fun _ => (1:ℝ)) p ν :=
    memLp_indicator_const p hE 1 (.inr hm.ne)
  obtain ⟨hu,ht⟩ := Green.inverse_weak h hs.symm EventuallyEq.rfl
  -- the gradient of the inverse
  have hq := hI (inverse h s).value (covector (inverse h s)) hu.toWeakDifferential
    (Lp.memLp (inverse h s).value) (Green.Energy.differential_mem (inverse h s)) _ (hp (6/5))
    (hp (3/2)) fun φ hφ => ht ⟨φ,(Green.test_univ φ).mp hφ⟩
  have hx : ν E ^ (1 / (3/2:ℝ≥0∞).toReal) = ENNReal.ofReal ((ν).real E ^ (2/3:ℝ)) := by
    rw [measureReal_def,← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hm.ne]
    norm_num
  have hx₀ : 0 ≤ (ν).real E ^ (2/3:ℝ) := by positivity
  rw [indicator_norm hE₀ (by norm_num) (by finiteness),hx] at hq
  have hq' : eLpNorm (covectorLength g (covector (inverse h s))) 3 ν ≤
      ENNReal.ofReal (max C 0 * (ν).real E ^ (2/3:ℝ)) := by
    rw [ENNReal.ofReal_mul (le_max_right _ _)]
    exact hq.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  have q₃ : MemLp (covectorLength g (covector (inverse h s))) 3 ν :=
    ⟨(Green.Energy.differential_mem (inverse h s)).1,hq'.trans_lt ENNReal.ofReal_lt_top⟩
  -- the size of the inverse
  have hK : 0 ≤ 3/2 * S ^ 2 * (ν).real E ^ (2/3:ℝ) := by positivity
  have hv : ∀ᵐ x ∂ν, |(inverse h s).value x| ≤ 3/2 * S ^ 2 * (ν).real E ^ (2/3:ℝ) :=
    (Green.inverse_indicator h hE₀ hm).mono fun x hx => by
      rw [abs_of_nonneg hx.1]
      exact hx.2
  have hi := poisson_paired c h s hΛ hc hD hK hv ((memLp_congr_ae hs).mpr (hp 2)) q₃ hw hF hG he
    w₂ F₂ G₁
  have hl : (∫ x, s x * w x ∂ν) = ∫ x in E, w x ∂ν := by
    rw [← integral_indicator hE]
    refine integral_congr_ae (hs.mono fun x hx => ?_)
    change s x * w x = _
    rw [hx]
    by_cases hxE : x ∈ E <;> simp [hxE]
  -- the two integrals on the right
  have hF' := integral_mul_le exponents.2.2 q₃ F₂ (fun _ => Real.sqrt_nonneg _)
    fun _ => Real.sqrt_nonneg _
  have b₁ : |∫ x, pair g (covector (inverse h s)) F x ∂ν| ≤
      max C 0 * (ν).real E ^ (2/3:ℝ) * N ν (3/2) (covectorLength g F) := by
    rw [← Real.norm_eq_abs]
    exact ((norm_integral_le_of_norm_le hF'.1 (.of_forall fun x => pair_abs_le hg _ _ x)).trans
      hF'.2).trans (mul_le_mul_of_nonneg_right (N_le (mul_nonneg (le_max_right _ _) hx₀) hq')
        (N_nonneg _))
  have b₂ : |∫ x, (inverse h s).value x * G x ∂ν| ≤
      3/2 * S ^ 2 * (ν).real E ^ (2/3:ℝ) * N ν 1 G := by
    have hG' := (memLp_one_iff_integrable.mp G₁).norm.const_mul
      (3/2 * S ^ 2 * (ν).real E ^ (2/3:ℝ))
    have hb : ∀ᵐ x ∂ν, ‖(inverse h s).value x * G x‖ ≤
        3/2 * S ^ 2 * (ν).real E ^ (2/3:ℝ) * ‖G x‖ := hv.mono fun x hx => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hG' hb).trans_eq ?_
    rw [integral_const_mul,N,eLpNorm_one_eq_lintegral_enorm,integral_norm_eq_lintegral_enorm G₁.1]
  rw [← hl,hi]
  refine ((abs_sub _ _).trans (add_le_add b₁ b₂)).trans_eq ?_
  ring

/-- The constant of the lemma as a function of the constant of the gradient estimate. -/
def endpointFactor (C : ℝ) : ℝ := 2 * (max C 0 + 3/2 * sobolevFactor 2 ^ 2)

/-- One superlevel set. The two signs of `w` are both contained in the hypothesis on `f`. -/
theorem superlevel_root {f : M → ℝ} {A l : ℝ} (hA : 0 ≤ A) (hl : 0 < l) (hf : MemLp f 2 ν)
    (hc : Continuous f) (h : ∀ E : Set M, MeasurableSet E → ν E < ⊤ →
      |∫ x in E, f x ∂ν| ≤ A * (ν).real E ^ (2/3:ℝ)) :
    ν {x | l < f x} < ⊤ ∧
      ENNReal.ofReal l * ν {x | l < f x} ^ (1/3:ℝ) ≤ ENNReal.ofReal A := by
  let E : Set M := {x | l < f x}
  have hE : MeasurableSet E := (isOpen_lt continuous_const hc).measurableSet
  have hm : ν E < ⊤ := by
    refine (measure_mono fun x hx => ?_).trans_lt (hf.meas_ge_lt_top (by norm_num) (by norm_num)
      (ε := l.toNNReal) (Real.toNNReal_pos.mpr hl).ne')
    exact Real.toNNReal_le_iff_le_coe.mpr ((show l < f x from hx).le.trans (le_abs_self _))
  refine ⟨hm,?_⟩
  have hi : IntegrableOn f E ν := by
    have h₁ : MemLp (E.indicator fun _ => (1:ℝ)) 2 ν := memLp_indicator_const 2 hE 1 (.inr hm.ne)
    have h₂ : Integrable (fun x => E.indicator (fun _ => (1:ℝ)) x * f x) ν := h₁.integrable_mul hf
    refine (integrable_indicator_iff hE).mp (h₂.congr (.of_forall fun x => ?_))
    by_cases hx : x ∈ E <;> simp [hx]
  have h₁ : l * (ν).real E ≤ ∫ x in E, f x ∂ν := by
    refine le_trans (le_of_eq ?_) (setIntegral_mono_on (integrableOn_const hm.ne) hi hE
      fun x hx => (show l < f x from hx).le)
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  have h₂ := h₁.trans ((le_abs_self _).trans (h E hE hm))
  change ENNReal.ofReal l * ν E ^ (1/3:ℝ) ≤ _
  rw [← ENNReal.ofReal_toReal hm.ne,ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (by norm_num),← ENNReal.ofReal_mul hl.le]
  refine ENNReal.ofReal_le_ofReal ?_
  change l * (ν).real E ^ (1/3:ℝ) ≤ A
  rcases (measureReal_nonneg (μ := ν) (s := E)).eq_or_lt with h₀ | h₀
  · rw [← h₀,Real.zero_rpow (by norm_num),mul_zero]
    exact hA
  · refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h₂) (Real.rpow_pos_of_pos h₀ (2/3))
    rw [mul_assoc,← Real.rpow_add h₀]
    norm_num

/-- **Testing the Poisson equation on superlevel sets.** By `weak_three_eq` the left side is
`sup λ μ{|w| > λ}^(1/3)`. -/
theorem weak_endpoint (hc : Comparable (GlobalChart.metric g c) 2)
    (hD : ∀ i j k : Fin 3, MemLp (fun y => fderiv ℝ (fun z => GlobalChart.metric g c z (b₃ i)
      (b₃ j)) y (b₃ k)) 2 volume) (hI : GradientBound hg C) (hw : ContMDiff I ℝ₀ ∞ w)
    (hF : SmoothCovector F) (hG : ContMDiff I ℝ₀ ∞ G)
    (he : ∀ x, laplacian hg w x = Green.delta hg F x + G x) (w₂ : MemLp w 2 ν)
    (F₂ : MemLp (covectorLength g F) (3/2) ν) (G₁ : MemLp G 1 ν) :
    Lorentz.weak ν w 3 ≤ ENNReal.ofReal (endpointFactor C) *
      (eLpNorm (covectorLength g F) (3/2) ν + eLpNorm G 1 ν) := by
  haveI : T2Space M := GlobalChart.hausdorff c
  have h : SobolevBound hg (sobolevFactor 2) := GlobalChart.sobolevBound c hg one_le_two hc
  have hs : ContDiff ℝ ∞ (coordinateForm g c) :=
    contDiffOn_univ.mp (MetricWeights.metric_on (GlobalChart.riemannian c hg)).smooth
  have hD' := derivative_entries hs hD
  let A := max C 0 * N ν (3/2) (covectorLength g F) + 3/2 * sobolevFactor 2 ^ 2 * N ν 1 G
  have nF : 0 ≤ N ν (3/2) (covectorLength g F) := N_nonneg _
  have nG : 0 ≤ N ν 1 G := N_nonneg _
  have nC : 0 ≤ max C 0 := le_max_right _ _
  have hA : 0 ≤ A := by positivity
  have hb (E : Set M) (hE : MeasurableSet E) (hm : ν E < ⊤) :
      |∫ x in E, w x ∂ν| ≤ A * (ν).real E ^ (2/3:ℝ) :=
    set_integral_le c h hI one_le_two hc hD' hw hF hG.continuous he w₂ F₂ G₁ hE hm
  have hb' (E : Set M) (hE : MeasurableSet E) (hm : ν E < ⊤) :
      |∫ x in E, -w x ∂ν| ≤ A * (ν).real E ^ (2/3:ℝ) := by
    rw [integral_neg,abs_neg]
    exact hb E hE hm
  have hr : ENNReal.ofReal (2 * A) ≤ ENNReal.ofReal (endpointFactor C) *
      (eLpNorm (covectorLength g F) (3/2) ν + eLpNorm G 1 ν) := by
    rw [eLpNorm_eq F₂,eLpNorm_eq G₁,← ENNReal.ofReal_add nF nG,← ENNReal.ofReal_mul (by
      unfold endpointFactor
      positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : 0 ≤ max C 0 * N ν 1 G := mul_nonneg nC nG
    have h₂ : 0 ≤ 3/2 * sobolevFactor 2 ^ 2 * N ν (3/2) (covectorLength g F) := by positivity
    unfold endpointFactor
    linarith only [h₁,h₂,show A = max C 0 * N ν (3/2) (covectorLength g F) +
      3/2 * sobolevFactor 2 ^ 2 * N ν 1 G from rfl]
  rw [weak_three_eq]
  refine (iSup₂_le fun l hl => ?_).trans hr
  obtain ⟨-,h₁⟩ := superlevel_root hA hl w₂ hw.continuous hb
  obtain ⟨-,h₂⟩ := superlevel_root (f := fun x => -w x) hA hl w₂.neg hw.continuous.neg hb'
  have hu : {x | l < ‖w x‖} ⊆ {x | l < w x} ∪ {x | l < -w x} := fun x hx =>
    lt_abs.mp (show l < |w x| from hx)
  calc
    _ ≤ ENNReal.ofReal l * (ν {x | l < w x} ^ (1/3:ℝ) + ν {x | l < -w x} ^ (1/3:ℝ)) :=
      mul_le_mul_right ((ENNReal.rpow_le_rpow ((measure_mono hu).trans (measure_union_le _ _))
        (by norm_num)).trans (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))) _
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal A := by
      rw [mul_add]
      exact add_le_add h₁ h₂
    _ = _ := by rw [← ENNReal.ofReal_add hA hA,two_mul]

end Curvature.Cartan.Remainder
