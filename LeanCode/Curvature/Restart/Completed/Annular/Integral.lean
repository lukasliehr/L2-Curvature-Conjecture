import Curvature.Restart.Completed.Annular.Phase

/-!
# Differentiation of phase integrals and smooth annular integrals

`st:fm149-1:parametric` and `st:fd149-1:annular-smooth`. Near a point of a chart the integral
is the restriction of the integral over one smooth extension of phase and amplitude. Its
derivatives through order `m` are the integrals of the derivatives. On an annulus every moment of
an `L²` class is finite, so the integral is smooth.
-/

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Restart.Completed.Annular

open Angular (Sphere)
open Initial.Differentiate (unit)
open Sobolev (Domain)

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {u : X × Sphere → ℝ} {a : X × Sphere → ℂ} {g : Domain 3 → ℂ} {m : ℕ∞}

/-- The integrand in a chart. -/
def chartIntegrand (I : ModelWithCorners ℝ E H) (u : X × Sphere → ℝ) (a : X × Sphere → ℂ)
    (g : Domain 3 → ℂ) (q : X) (ξ : Domain 3) (y : E) : ℂ :=
  integrand u a g ((extChartAt I q).symm y) ξ

section Parametric

variable (hu : LocallyExtends (I.prod (𝓡 2)) ∞ u) (ha : LocallyExtends (I.prod (𝓡 2)) ∞ a)
    (hg : ∀ j : ℕ, (j:ℕ∞) ≤ m → Integrable (fun ξ => (1 + ‖ξ‖) ^ j • g ξ) volume)
include hu ha hg

/-- One dominated family on an open set of the model space represents the integrand on the chart. -/
theorem exists_model {p q : X} (hp : p ∈ (extChartAt I q).source) :
    ∃ (O : Set E) (G : E → Domain 3 → ℂ), IsOpen O ∧ extChartAt I q p ∈ O ∧
      Dominated volume O m G ∧ ∀ y ∈ (extChartAt I q).target ∩ O, ∀ ξ,
        chartIntegrand I u a g q ξ y = G y ξ := by
  obtain ⟨r,hr,V,hV,he⟩ := exists_extension hu hp
  obtain ⟨s,hs,A,hA,he'⟩ := exists_extension ha hp
  set c := extChartAt I q p
  haveI := FiniteDimensional.proper ℝ E
  refine ⟨ball c (min r s),integrand V A g,isOpen_ball,mem_ball_self (lt_min hr hs),
    integrand_dominated hV hA (isCompact_closedBall c (min r s)) ball_subset_closedBall hg,
    fun y hy ξ => ?_⟩
  have hz := (extChartAt I q).map_target hy.1
  have hb : ∀ t, min r s ≤ t → extChartAt I q ((extChartAt I q).symm y) ∈ closedBall c t := by
    intro t ht
    rw [(extChartAt I q).right_inv hy.1]
    exact ball_subset_closedBall (ball_subset_ball ht hy.2)
  have h₁ := he _ hz (hb r (min_le_left _ _)) (unit ξ)
  have h₂ := he' _ hz (hb s (min_le_right _ _)) (unit ξ)
  rw [(extChartAt I q).right_inv hy.1] at h₁ h₂
  rw [chartIntegrand,integrand,integrand,h₁,h₂]

/-- The phase integral has class `C^m` by local extension, `0 ≤ m ≤ ∞`. -/
theorem phaseIntegral_extends : LocallyExtends I m (phaseIntegral u a g) := by
  intro p q hp
  obtain ⟨O,G,hO,hc,hG,he⟩ := exists_model hu ha hg hp
  refine ⟨fun y => ∫ ξ, G y ξ,O,hO,hc,hG.contDiffOn hO,fun y hy => ?_⟩
  exact integral_congr_ae (.of_forall fun ξ => (he y hy ξ).symm)

/-- The coordinate derivatives through order `m` are the integrals of the coordinate derivatives of
the integrand, at every point of every chart including a time cap. -/
theorem phaseIntegral_derivative (q : X) {y : E} (hy : y ∈ (extChartAt I q).target) {j : ℕ}
    (hj : (j:ℕ∞) ≤ m) :
    Integrable (fun ξ => iteratedFDerivWithin ℝ j (chartIntegrand I u a g q ξ)
        (extChartAt I q).target y) volume ∧
      iteratedFDerivWithin ℝ j (phaseIntegral u a g ∘ (extChartAt I q).symm)
        (extChartAt I q).target y =
          ∫ ξ, iteratedFDerivWithin ℝ j (chartIntegrand I u a g q ξ) (extChartAt I q).target y := by
  obtain ⟨O,G,hO,hc,hG,he⟩ := exists_model hu ha hg ((extChartAt I q).map_target hy)
  rw [(extChartAt I q).right_inv hy] at hc
  set T := (extChartAt I q).target
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_extChartAt_target q
  have hn : T ∩ O ∈ 𝓝[T] y := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hc))
  have h {f φ : E → ℂ} (hf : ∀ z ∈ T ∩ O, f z = φ z) (hφ : ContDiffOn ℝ m φ O) :
      iteratedFDerivWithin ℝ j f T y = iteratedFDeriv ℝ j φ y := by
    have hj' : ((j:ℕ∞):ℕ∞ω) ≤ m := by exact_mod_cast hj
    rw [Filter.EventuallyEq.iteratedFDerivWithin_eq (eventually_of_mem hn hf) (hf y ⟨hy,hc⟩)]
    exact iteratedFDerivWithin_eq_iteratedFDeriv hT
      ((hφ.of_le hj').contDiffAt (hO.mem_nhds hc)) hy
  have hi : (fun ξ => iteratedFDerivWithin ℝ j (chartIntegrand I u a g q ξ) T y) =ᵐ[volume]
      fun ξ => iteratedFDeriv ℝ j (fun z => G z ξ) y :=
    hG.smooth.mono fun ξ hξ => h (fun z hz => he z hz ξ) hξ
  refine ⟨(hG.integrable hj hc).congr hi.symm,?_⟩
  rw [integral_congr_ae hi,← hG.iteratedFDeriv_integral hO hj hc]
  exact h (fun z hz => integral_congr_ae (.of_forall (he z hz))) (hG.contDiffOn hO)

end Parametric

/-- The moment of order `m` controls the lower ones. -/
theorem lower_moments {m : ℕ} (hg : Integrable (fun ξ => (1 + ‖ξ‖) ^ m • g ξ) volume) (j : ℕ)
    (hj : (j:ℕ∞) ≤ (m:ℕ∞)) : Integrable (fun ξ => (1 + ‖ξ‖) ^ j • g ξ) volume := by
  have hj' : j ≤ m := by exact_mod_cast hj
  have hp (ξ : Domain 3) : 0 < 1 + ‖ξ‖ := by positivity
  have hc : Continuous fun ξ : Domain 3 => ((1 + ‖ξ‖) ^ (m-j))⁻¹ :=
    (by fun_prop : Continuous fun ξ : Domain 3 => (1 + ‖ξ‖) ^ (m-j)).inv₀
      fun ξ => (pow_pos (hp ξ) _).ne'
  refine (hg.norm.mono' (hc.aestronglyMeasurable.smul hg.1) (.of_forall fun ξ => ?_)).congr
    (.of_forall fun ξ => ?_)
  · rw [Pi.smul_apply',norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ξ))))
  · change ((1 + ‖ξ‖) ^ (m-j))⁻¹ • (1 + ‖ξ‖) ^ m • g ξ = _
    rw [smul_smul,← pow_sub_mul_pow _ hj',inv_mul_cancel_left₀ (pow_pos (hp ξ) _).ne']

/-- Differentiation of phase integrals with one finite moment of order `m`. -/
theorem parametric (hu : LocallyExtends (I.prod (𝓡 2)) ∞ u)
    (ha : LocallyExtends (I.prod (𝓡 2)) ∞ a) {m : ℕ}
    (hg : Integrable (fun ξ => (1 + ‖ξ‖) ^ m • g ξ) volume) :
    LocallyExtends I m (phaseIntegral u a g) ∧
      ∀ (q : X), ∀ y ∈ (extChartAt I q).target, ∀ j ≤ m,
        Integrable (fun ξ => iteratedFDerivWithin ℝ j (chartIntegrand I u a g q ξ)
            (extChartAt I q).target y) volume ∧
          iteratedFDerivWithin ℝ j (phaseIntegral u a g ∘ (extChartAt I q).symm)
            (extChartAt I q).target y = ∫ ξ, iteratedFDerivWithin ℝ j
              (chartIntegrand I u a g q ξ) (extChartAt I q).target y :=
  ⟨phaseIntegral_extends hu ha (m := m) (lower_moments hg),fun q _ hy _ hj =>
    phaseIntegral_derivative hu ha (m := m) (lower_moments hg) q hy (by exact_mod_cast hj)⟩

/-- With all moments the phase integral is smooth. -/
theorem parametric_smooth (hu : LocallyExtends (I.prod (𝓡 2)) ∞ u)
    (ha : LocallyExtends (I.prod (𝓡 2)) ∞ a)
    (hg : ∀ m : ℕ, Integrable (fun ξ => (1 + ‖ξ‖) ^ m • g ξ) volume) :
    LocallyExtends I ∞ (phaseIntegral u a g) :=
  phaseIntegral_extends (m := ⊤) hu ha fun j _ => hg j

/-- The integral `S_uf = ∫ e^{i|ξ|u(·,ξ/|ξ|)}f(ξ) dξ` with integrand zero at the origin. -/
def waveIntegral (u : X × Sphere → ℝ) (f : Domain 3 → ℂ) (x : X) : ℂ :=
  ∫ ξ, if ξ = 0 then 0 else Complex.exp (Complex.I * (‖ξ‖:ℂ) * (u (x,unit ξ) : ℂ)) * f ξ

omit [TopologicalSpace X] in
theorem waveIntegral_eq (u : X × Sphere → ℝ) (f : Domain 3 → ℂ) :
    waveIntegral u f = phaseIntegral u (fun _ => 1) f := by
  funext x
  simp only [waveIntegral,phaseIntegral,integrand,mul_one]

section Annulus

variable {f : Domain 3 → ℂ} {δ R : ℝ}

/-- Every moment of an `L²` class on an annulus is finite. -/
theorem annular_moment (hf : MemLp f 2 volume)
    (hA : ∀ᵐ ξ, ξ ∉ {ξ : Domain 3 | δ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R} → f ξ = 0) (j : ℕ) :
    Integrable (fun ξ => (1 + ‖ξ‖) ^ j • f ξ) volume := by
  haveI : IsFiniteMeasure (volume.restrict (closedBall (0 : Domain 3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have h₁ : IntegrableOn f (closedBall (0 : Domain 3) R) volume :=
    memLp_one_iff_integrable.mp ((hf.restrict _).mono_exponent (by norm_num))
  have hi : Integrable f volume := by
    refine ((integrable_indicator_iff measurableSet_closedBall).mpr h₁).congr ?_
    filter_upwards [hA] with ξ hξ
    by_cases h : ξ ∈ closedBall (0 : Domain 3) R
    · exact indicator_of_mem h f
    · rw [indicator_of_notMem h,hξ fun h' => h (mem_closedBall_zero_iff.mpr h'.2)]
  have hc : Continuous fun ξ : Domain 3 => (1 + ‖ξ‖) ^ j := by fun_prop
  refine (hi.norm.const_mul ((1 + |R|) ^ j)).mono' (hc.aestronglyMeasurable.smul hi.1) ?_
  filter_upwards [hA] with ξ hξ
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  by_cases h : ξ ∈ {ξ : Domain 3 | δ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R}
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (norm_nonneg _)
    exact add_le_add_right (h.2.trans (le_abs_self R)) 1
  · rw [hξ h,norm_zero,mul_zero,mul_zero]

omit [TopologicalSpace X] in
/-- The value at each point only depends on the class. -/
theorem waveIntegral_congr {f' : Domain 3 → ℂ} (h : f =ᵐ[volume] f') (u : X × Sphere → ℝ) :
    waveIntegral u f = waveIntegral u f' := by
  funext x
  refine integral_congr_ae (h.mono fun ξ hξ => ?_)
  simp only [hξ]

variable (hu : SmoothScalar (I.prod (𝓡 2)) u) (hf : MemLp f 2 volume)
    (hA : ∀ᵐ ξ, ξ ∉ {ξ : Domain 3 | δ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R} → f ξ = 0)
include hu hf hA

/-- `S_uf` is smooth by local extension for an `L²` class on an annulus. -/
theorem waveIntegral_smooth : LocallyExtends I ∞ (waveIntegral u f) := by
  rw [waveIntegral_eq]
  exact phaseIntegral_extends (m := ⊤) (smoothScalar_iff.mp hu) (.const 1)
    fun j _ => annular_moment hf hA j

/-- Coordinate derivatives of every finite order can be taken inside the integral. -/
theorem waveIntegral_derivative (q : X) {y : E} (hy : y ∈ (extChartAt I q).target) (j : ℕ) :
    Integrable (fun ξ => iteratedFDerivWithin ℝ j (chartIntegrand I u (fun _ => 1) f q ξ)
        (extChartAt I q).target y) volume ∧
      iteratedFDerivWithin ℝ j (waveIntegral u f ∘ (extChartAt I q).symm)
        (extChartAt I q).target y = ∫ ξ, iteratedFDerivWithin ℝ j
          (chartIntegrand I u (fun _ => 1) f q ξ) (extChartAt I q).target y := by
  rw [waveIntegral_eq]
  exact phaseIntegral_derivative (m := ⊤) (smoothScalar_iff.mp hu) (.const 1)
    (fun j _ => annular_moment hf hA j) q hy le_top

/-- The same statement for an iterated partial derivative along given vectors. -/
theorem waveIntegral_partial (q : X) {y : E} (hy : y ∈ (extChartAt I q).target) {j : ℕ}
    (v : Fin j → E) :
    Integrable (fun ξ => iteratedFDerivWithin ℝ j (chartIntegrand I u (fun _ => 1) f q ξ)
        (extChartAt I q).target y v) volume ∧
      iteratedFDerivWithin ℝ j (waveIntegral u f ∘ (extChartAt I q).symm)
        (extChartAt I q).target y v = ∫ ξ, iteratedFDerivWithin ℝ j
          (chartIntegrand I u (fun _ => 1) f q ξ) (extChartAt I q).target y v := by
  obtain ⟨hi,he⟩ := waveIntegral_derivative hu hf hA q hy j
  refine ⟨(ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℂ v).integrable_comp hi,?_⟩
  rw [he,ContinuousMultilinearMap.integral_apply hi]

end Annulus

end Curvature.Restart.Completed.Annular
