import Curvature.Sobolev.ComplexTests
import Curvature.Sobolev.IntegralPlancherel
import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Sobolev.SchwartzDensity

/-!
# Weak derivatives and Fourier multipliers

For `sc:fourier:plancherel` (b)–(c) it is convenient to treat every
finite ordered derivative in a single argument. Compact complex tests
are dense in Schwartz space, so the weak identity extends to a continuous
identity on all Schwartz tests. A polynomial multiplier applied to an
`L²` representative is locally integrable before any global bound is known.
-/

noncomputable section

open MeasureTheory FourierTransform TopologicalSpace LineDeriv
open scoped Distributions SchwartzMap Real ContDiff

namespace Curvature.Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Iterated real differentiation of scalar Schwartz tests. -/
def schwartzD : List V → 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | v :: vs => lineDerivOpCLM ℂ _ v ∘L schwartzD vs

theorem schwartzD_coe (vs : List V) (φ : 𝓢(V, ℂ)) :
    (schwartzD vs φ : V → ℂ) = directional vs φ := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext x
    change (∂_{v} (schwartzD vs φ)) x = _
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, ih, directional]

/-- Symbol for one direction, with the exact `2πi` factor. -/
def symbol (vs : List V) (ξ : V) : ℂ :=
  (vs.map (fun v ↦ 2 * π * Complex.I * Complex.ofReal (inner ℝ ξ v))).prod

theorem continuous_symbol (vs : List V) : Continuous (symbol vs) := by
  induction vs with
  | nil => exact continuous_const
  | cons v vs ih =>
    change Continuous fun ξ ↦ 2 * π * Complex.I * Complex.ofReal (inner ℝ ξ v) * symbol vs ξ
    fun_prop

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Integration by parts cancels exactly the signs in the inverse transform
of the differentiated test, including the empty list. -/
theorem signed_fourierInv_schwartzD (vs : List V) (φ : 𝓢(V, ℂ)) (ξ : V) :
    ((-1 : ℝ) ^ vs.length) • (𝓕⁻ (schwartzD vs φ)) ξ =
      symbol vs ξ * 𝓕⁻ φ ξ := by
  induction vs with
  | nil => simp [schwartzD, symbol]
  | cons v vs ih =>
    change ((-1 : ℝ) ^ (vs.length + 1)) • (𝓕⁻ (∂_{v} (schwartzD vs φ))) ξ =
      (2 * π * Complex.I * Complex.ofReal (inner ℝ ξ v) * symbol vs ξ) * 𝓕⁻ φ ξ
    rw [SchwartzMap.fourierInv_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul, pow_succ,
      Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_one, mul_assoc (_ * _ * Complex.I * _), ← ih, Complex.real_smul]
    ring

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem weakDeriv_iff_schwartz (vs : List (Domain d)) (f g : L2Class d E) :
    HasWeakDeriv volume ⊤ vs f g ↔
      ∀ φ : 𝓢(Domain d, ℂ), (g : 𝓢'(Domain d, E)) φ =
        ((-1 : ℝ) ^ vs.length) • (f : 𝓢'(Domain d, E)) (schwartzD vs φ) := by
  have hf := (Lp.memLp f).locallyIntegrable (by norm_num)
  have hg := (Lp.memLp g).locallyIntegrable (by norm_num)
  rw [weakDeriv_iff_complex_tests (hf.locallyIntegrableOn _) (hg.locallyIntegrableOn _)]
  constructor
  · intro h φ
    let A := (g : 𝓢'(Domain d, E))
    let B := (f : 𝓢'(Domain d, E))
    have hc : IsClosed {ψ | A ψ = ((-1 : ℝ) ^ vs.length) • B (schwartzD vs ψ)} :=
      isClosed_eq A.continuous (continuous_const.smul (B.continuous.comp (schwartzD vs).continuous))
    refine closure_minimal ?_ hc (dense_compact_schwartz φ)
    intro ψ hψ
    let η : 𝓓((⊤ : Opens (Domain d)), ℂ) := ⟨ψ, ψ.smooth ⊤, hψ, Set.subset_univ _⟩
    change (g : 𝓢'(Domain d, E)) ψ = _ • (f : 𝓢'(Domain d, E)) (schwartzD vs ψ)
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, schwartzD_coe]
    have he := h η
    rw [← directional_testD] at he
    exact he
  · intro h φ
    have he := h (φ.hasCompactSupport.toSchwartzMap φ.contDiff)
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, schwartzD_coe] at he
    rw [← directional_testD]
    exact he

private theorem fourier_test (f : L2Class d E) (φ : 𝓢(Domain d, ℂ)) :
    (f : 𝓢'(Domain d, E)) φ = ∫ ξ, 𝓕⁻ φ ξ • (𝓕 f : L2Class d E) ξ := by
  rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
    TemperedDistribution.fourier_apply, fourier_fourierInv_eq]

private theorem weighted_test (vs : List (Domain d)) (f : L2Class d E)
    (φ : 𝓢(Domain d, ℂ)) :
    ((-1 : ℝ) ^ vs.length) • (f : 𝓢'(Domain d, E)) (schwartzD vs φ) =
      ∫ ξ, 𝓕⁻ φ ξ • symbol vs ξ • (𝓕 f : L2Class d E) ξ := by
  rw [fourier_test, ← integral_smul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  dsimp only
  rw [← smul_assoc, signed_fourierInv_schwartzD, mul_comm, mul_smul]

/-- Identification of a specified weak derivative before asserting that
any weighted class exists. -/
theorem weakDeriv_iff_fourier (vs : List (Domain d)) (f g : L2Class d E) :
    HasWeakDeriv volume ⊤ vs f g ↔
      (𝓕 g : L2Class d E) =ᵐ[volume] (fun ξ ↦ symbol vs ξ • (𝓕 f : L2Class d E) ξ) := by
  rw [weakDeriv_iff_schwartz]
  constructor
  · intro h
    apply eq_ae_of_schwartz_integrals
    · have hloc := (Lp.memLp (𝓕 f : L2Class d E)).locallyIntegrable (by norm_num)
      exact locallyIntegrable_iff.mpr fun K hk ↦ (hloc.integrableOn_isCompact hk).continuousOn_smul
        (continuous_symbol vs).continuousOn hk
    · intro ψ
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        h, weighted_test, fourierInv_fourier_eq]
  · intro h φ
    rw [fourier_test g, weighted_test]
    apply integral_congr_ae
    filter_upwards [h] with ξ hξ using by rw [hξ]

theorem exists_weakDeriv_iff (vs : List (Domain d)) (f : L2Class d E) :
    (∃ g : L2Class d E, HasWeakDeriv volume ⊤ vs f g) ↔
      MemLp (fun ξ ↦ symbol vs ξ • (𝓕 f : L2Class d E) ξ) 2 := by
  constructor
  · rintro ⟨g, hg⟩
    exact (Lp.memLp _).ae_eq ((weakDeriv_iff_fourier vs f g).mp hg)
  · intro h
    refine ⟨𝓕⁻ (h.toLp _), (weakDeriv_iff_fourier _ _ _).mpr ?_⟩
    rw [fourier_fourierInv_eq]
    exact h.coeFn_toLp

theorem weak_coordinate_fourier (j : Fin d) (f g : L2Class d E) :
    HasWeakDeriv volume ⊤ [axis j] f g ↔
      (𝓕 g : L2Class d E) =ᵐ[volume]
        (fun ξ ↦ (2 * π * Complex.I) • (ξ j • (𝓕 f : L2Class d E) ξ)) := by
  rw [weakDeriv_iff_fourier]
  simp [symbol, axis, EuclideanSpace.inner_single_right, mul_smul, Complex.coe_smul]

/-- `sc:fourier:plancherel` (b), including the exact unscaled finiteness test. -/
theorem exists_weak_coordinate_iff (j : Fin d) (f : L2Class d E) :
    (∃ g : L2Class d E, HasWeakDeriv volume ⊤ [axis j] f g) ↔
      MemLp (fun ξ ↦ ξ j • (𝓕 f : L2Class d E) ξ) 2 := by
  let c := (2 * π * Complex.I : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨g, hg⟩
    have he := (weak_coordinate_fourier j f g).mp hg
    refine ((Lp.memLp (𝓕 g : L2Class d E)).const_smul c⁻¹).ae_eq ?_
    filter_upwards [he] with ξ hξ
    rw [Pi.smul_apply, hξ, inv_smul_smul₀ hc]
  · intro h
    have hm := h.const_smul c
    refine ⟨𝓕⁻ (hm.toLp _), (weak_coordinate_fourier _ _ _).mpr ?_⟩
    rw [fourier_fourierInv_eq]
    exact hm.coeFn_toLp

end Curvature.Sobolev
