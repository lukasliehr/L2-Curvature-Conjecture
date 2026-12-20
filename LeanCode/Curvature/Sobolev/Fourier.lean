import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Fourier conventions and the unitary extension

The sign of the kernel and the factor of `2π` in the derivative are checked
against the transforms on functions, Schwartz maps and `L²` classes separately.
A pointwise formula for an `L¹` input makes no choice of values of an `L²` class.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped Real SchwartzMap LineDeriv

namespace Curvature.Sobolev

/-- Euclidean coordinates of Definition 4.1 (`st:fourier:conventions`). -/
abbrev Domain (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- TeX pairs are linear in their first argument, including in the function spaces. -/
def pairing (𝕜 : Type*) {E : Type*} [Inner 𝕜 E] (u v : E) : 𝕜 := inner 𝕜 v u

theorem pairing_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (c : 𝕜) (u v : E) :
    pairing 𝕜 (c • u) v = c * pairing 𝕜 u v :=
  inner_smul_right _ _ _

section Integral
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The two kernels have frequencies `-2 * π` and `2 * π`. -/
def kernel (ω : ℝ) (x ξ : V) : ℂ :=
  Complex.exp (↑(ω * inner ℝ x ξ) * Complex.I)

@[simp] theorem norm_kernel (ω : ℝ) (x ξ : V) : ‖kernel ω x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Absolute convergence for both signs of `sc:fourier:normalization`. -/
theorem integrable_kernel_smul {f : V → E} (hf : Integrable f) (ω : ℝ) (ξ : V) :
    Integrable fun x ↦ kernel ω x ξ • f x := by
  have hc : Continuous (fun x ↦ kernel ω x ξ) := by unfold kernel; fun_prop
  refine hf.norm.mono' (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun x ↦ by simp [norm_smul]

/-- Changing the original representative leaves every integral unchanged. -/
theorem kernel_integral_congr {f g : V → E} (h : f =ᵐ[volume] g) (ω : ℝ) (ξ : V) :
    ∫ x, kernel ω x ξ • f x = ∫ x, kernel ω x ξ • g x := by
  apply integral_congr_ae
  filter_upwards [h] with x hx using by rw [hx]

/-- The `L¹` bound with constant one, simultaneously for both signs. -/
theorem norm_kernel_integral_le (f : Lp E 1 (volume : Measure V)) (ω : ℝ) (ξ : V) :
    ‖∫ x, kernel ω x ξ • f x‖ ≤ ‖f‖ := by
  apply (norm_integral_le_integral_norm _).trans
  simpa only [norm_smul, norm_kernel, one_mul] using (L1.norm_eq_integral_norm f).symm.le

/-- The negative sign is the forward transform. -/
theorem fourier_integral (f : V → E) (ξ : V) :
    𝓕 f ξ = ∫ x, kernel (-2 * π) x ξ • f x :=
  Real.fourier_eq' f ξ

/-- The positive sign is the inverse transform. -/
theorem fourierInv_integral (f : V → E) (ξ : V) :
    𝓕⁻ f ξ = ∫ x, kernel (2 * π) x ξ • f x :=
  Real.fourierInv_eq' f ξ

theorem continuous_fourier_pair (f : Lp E 1 (volume : Measure V)) :
    Continuous (𝓕 (f : V → E)) ∧ Continuous (𝓕⁻ (f : V → E)) := by
  have hc : Continuous (𝓕 (f : V → E)) := (Real.Lp.fourierTransform f).continuous
  refine ⟨hc, ?_⟩
  rw [show 𝓕⁻ (f : V → E) = fun v ↦ 𝓕 (f : V → E) (-v) from
    funext <| Real.fourierInv_eq_fourier_neg _]
  exact hc.comp continuous_neg

end Integral

section Schwartz
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- `st:fourier:foundational-fourier` on mathlib Schwartz maps. Each equality
is pointwise, without an exceptional set depending on the frequency. -/
theorem schwartz_integrals (f : 𝓢(V, E)) (ξ : V) :
    (𝓕 f) ξ = (∫ x, kernel (-2 * π) x ξ • f x) ∧
    (𝓕⁻ f) ξ = (∫ x, kernel (2 * π) x ξ • f x) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe]
  exact ⟨fourier_integral _ _, fourierInv_integral _ _⟩

theorem schwartz_inverse (f : 𝓢(V, E)) : 𝓕⁻ (𝓕 f) = f ∧ 𝓕 (𝓕⁻ f) = f :=
  ⟨fourierInv_fourier_eq f, fourier_fourierInv_eq f⟩

omit [CompleteSpace E] in
theorem schwartz_derivative {d : ℕ} (f : 𝓢(Domain d, E)) (j : Fin d) (ξ : Domain d) :
    (𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} f)) ξ =
      (2 * π * Complex.I) • (ξ j • (𝓕 f) ξ) := by
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), EuclideanSpace.inner_single_right]
  simp

omit [CompleteSpace E] in
/-- `sc:fourier:plancherel` (a). A continuous linear map is determined on
the Schwartz classes by density, for either sign of the kernel. -/
theorem fourier_extension_unique
    (U W : Lp E 2 (volume : Measure V) →L[ℂ] Lp E 2 (volume : Measure V))
    (h : ∀ f : 𝓢(V, E), U (f.toLp 2) = W (f.toLp 2)) : U = W := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ (E := V) E 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  exact DFunLike.coe_injective (hd.equalizer U.continuous W.continuous (funext h))

/-- The two-sided isometric equivalence is the unique continuous extension in
each direction, also for the zero-dimensional target. -/
theorem plancherel_extension :
    (∃! U : Lp E 2 (volume : Measure V) →L[ℂ] Lp E 2 (volume : Measure V),
      ∀ f : 𝓢(V, E), U (f.toLp 2) = (𝓕 f).toLp 2) ∧
    (∃! W : Lp E 2 (volume : Measure V) →L[ℂ] Lp E 2 (volume : Measure V),
      ∀ f : 𝓢(V, E), W (f.toLp 2) = (𝓕⁻ f).toLp 2) := by
  let L := Lp.fourierTransformₗᵢ V E
  constructor
  · refine ⟨L.toContinuousLinearEquiv.toContinuousLinearMap, SchwartzMap.toLp_fourier_eq,
      fun U hU ↦ fourier_extension_unique _ _ (fun f ↦ ?_)⟩
    exact (hU f).trans (SchwartzMap.toLp_fourier_eq f).symm
  · refine ⟨L.symm.toContinuousLinearEquiv.toContinuousLinearMap, SchwartzMap.toLp_fourierInv_eq,
      fun W hW ↦ fourier_extension_unique _ _ (fun f ↦ ?_)⟩
    exact (hW f).trans (SchwartzMap.toLp_fourierInv_eq f).symm

theorem plancherel (f g : Lp E 2 (volume : Measure V)) :
    𝓕⁻ (𝓕 f) = f ∧ 𝓕 (𝓕⁻ f) = f ∧ ‖𝓕 f‖ = ‖f‖ ∧
    pairing ℂ (𝓕 f) (𝓕 g) = pairing ℂ f g ∧
    pairing ℂ (𝓕⁻ f) (𝓕⁻ g) = pairing ℂ f g :=
  ⟨fourierInv_fourier_eq f, fourier_fourierInv_eq f, Lp.norm_fourier_eq f,
    Lp.inner_fourier_eq g f, (Lp.fourierTransformₗᵢ V E).symm.inner_map_map g f⟩

theorem schwartz_plancherel (f g : 𝓢(V, E)) :
    pairing ℂ ((𝓕 f).toLp 2) ((𝓕 g).toLp 2) = pairing ℂ (f.toLp 2) (g.toLp 2) ∧
    pairing ℂ ((𝓕⁻ f).toLp 2) ((𝓕⁻ g).toLp 2) = pairing ℂ (f.toLp 2) (g.toLp 2) := by
  rw [← SchwartzMap.toLp_fourier_eq f, ← SchwartzMap.toLp_fourier_eq g,
    ← SchwartzMap.toLp_fourierInv_eq f, ← SchwartzMap.toLp_fourierInv_eq g]
  exact (plancherel (f.toLp 2) (g.toLp 2)).2.2.2

end Schwartz
end Curvature.Sobolev
