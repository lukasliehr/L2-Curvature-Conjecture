import Curvature.Sobolev.Fourier
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Fourier transforms, multipliers and the Riesz representation

Remark 4.3 (`st:fourier:background`), items (1)–(3), (6) and (11).
The transform on Schwartz maps permits arbitrary complex Banach targets.
The Hilbert structure is needed for the $L^2$ isometry.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap LineDeriv RealInnerProductSpace Real

namespace Curvature.Fourier

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E]

theorem fourier_L2 [InnerProductSpace ℂ E] [CompleteSpace E]
    (f g : Lp E 2 (volume : Measure V)) (c : ℂ) (φ : 𝓢(V, E)) :
    𝓕 (f + c • g) = 𝓕 f + c • 𝓕 g ∧ 𝓕 (φ.toLp 2) = (𝓕 φ).toLp 2 ∧
    𝓕⁻ (𝓕 f) = f ∧ 𝓕 (𝓕⁻ f) = f ∧ ‖𝓕 f‖ = ‖f‖ ∧
    Sobolev.pairing ℂ (𝓕 f) (𝓕 g) = Sobolev.pairing ℂ f g := by
  obtain ⟨hl, hr, hn, hi, _⟩ := Sobolev.plancherel f g
  refine ⟨?_, SchwartzMap.toLp_fourier_eq φ, hl, hr, hn, hi⟩
  let L := Lp.fourierTransformₗᵢ V E
  exact (map_add L f (c • g)).trans (congrArg (L f + ·) (map_smul L c g))

section Schwartz

variable [NormedSpace ℂ E]

theorem schwartz_multiplier (f : 𝓢(V, E)) (m x ξ : V) :
    (∂_{m} f) x = fderiv ℝ f x m ∧
    (𝓕 (∂_{m} f)) ξ = (2 * π * Complex.I) • (⟪ξ, m⟫ • (𝓕 f) ξ) := by
  constructor
  · rw [SchwartzMap.lineDerivOp_apply, (f.differentiable x).lineDeriv_eq_fderiv]
  · rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]

theorem schwartz_density (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p < ∞) (μ : Measure V)
    [μ.HasTemperateGrowth] [IsFiniteMeasureOnCompacts μ] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : DenseRange (SchwartzMap.toLpCLM ℝ E p μ) :=
  SchwartzMap.denseRange_toLpCLM hp.ne

theorem volume_haar (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    (volume : Measure V).IsAddHaarMeasure ∧
      IsFiniteMeasureOnCompacts (volume : Measure V) ∧ (volume : Measure V).HasTemperateGrowth :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem schwartz_equivalence [CompleteSpace E] :
    ∃ L : 𝓢(V, E) ≃ₗ[ℂ] 𝓢(V, E), (∀ f, L f = 𝓕 f) ∧ ∀ g, L.symm g = 𝓕⁻ g :=
  ⟨FourierTransform.fourierEquiv ℂ (𝓢(V, E)), fun _ => rfl, fun _ => rfl⟩

theorem schwartz_kernel_formulas (f : 𝓢(V, E)) (ξ : V) :
    (𝓕 f) ξ = (∫ x, Sobolev.kernel (-2 * π) x ξ • f x) ∧
    (𝓕⁻ f) ξ = (∫ x, Sobolev.kernel (2 * π) x ξ • f x) ∧
    ∀ ω : ℝ, Integrable (fun x => Sobolev.kernel ω x ξ • f x) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe]
  exact ⟨Sobolev.fourier_integral _ _, Sobolev.fourierInv_integral _ _,
    fun ω => Sobolev.integrable_kernel_smul f.integrable ω ξ⟩

end Schwartz

/-- Riesz in the manuscript's first-linear pairing convention. -/
theorem riesz_representation {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (L : E →L[𝕜] 𝕜) :
    ∃! w : E, (∀ v, L v = Sobolev.pairing 𝕜 v w) ∧ ‖w‖ = ‖L‖ := by
  let R := InnerProductSpace.toDual 𝕜 E
  refine ⟨R.symm L, ⟨fun v => ?_, R.symm.norm_map _⟩, ?_⟩
  · exact DFunLike.congr_fun (R.apply_symm_apply L).symm v
  · intro w hw
    apply R.injective
    rw [R.apply_symm_apply]
    exact ContinuousLinearMap.ext fun v => (hw.1 v).symm

end Curvature.Fourier
