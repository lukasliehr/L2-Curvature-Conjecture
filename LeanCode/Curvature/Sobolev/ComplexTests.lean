import Curvature.Sobolev.WeakDerivative
import Curvature.Sobolev.Complexification

/-!
# Changing the test field and the target of a weak derivative

The test identity is bilinear. In particular, passage to complex-valued
tests introduces no complex conjugation. All derivatives are taken over ℝ.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions

namespace Curvature.Sobolev
variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens V} [NormedAddCommGroup E] [NormedAddCommGroup F] {vs : List V}

theorem testD_postcomp [NormedSpace ℝ E] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (vs : List V) (φ : 𝓓(Ω, E)) :
    testD vs (TestFunction.postcompCLM T φ) =
      TestFunction.postcompCLM T (testD vs φ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    ext x
    have hd := (testD vs φ).contDiff.differentiable (by simp) x
    rw [testD_cons, ih, TestFunction.postcompCLM_apply, TestFunction.postcompCLM_apply,
      Function.comp_apply, testD_cons, (T.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl

variable [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V} {f g : V → E}

/-- Commuting an actual bounded real-linear operator with a weak derivative. -/
theorem HasWeakDeriv.postcomp [NormedSpace ℝ E] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] (h : HasWeakDeriv μ Ω vs f g) (T : E →L[ℝ] F) :
    HasWeakDeriv μ Ω vs (T ∘ f) (T ∘ g) := by
  refine ⟨T.locallyIntegrableOn_comp h.source, T.locallyIntegrableOn_comp h.target, fun φ ↦ ?_⟩
  have he := congrArg T (h.equation φ)
  rw [← T.integral_comp_comm (integrable_test_smul h.target φ), map_smul,
    ← T.integral_comp_comm (integrable_test_smul h.source (testD vs φ))] at he
  simpa only [map_smul, Function.comp_apply] using he

/-- Weak derivatives of real data are exactly those of their isometric images. -/
theorem weakDeriv_embed_iff [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    HasWeakDeriv μ Ω vs (Complexified.embed ∘ f) (Complexified.embed ∘ g) ↔
      HasWeakDeriv μ Ω vs f g := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  constructor
  · intro h
    simpa [Function.comp_def] using h.postcomp (Complexified.realPart E)
  · intro h
    exact h.postcomp Complexified.embed.toContinuousLinearMap

variable [NormedSpace ℂ E]

private theorem split_smul (z : ℂ) (u : E) :
    z • u = z.re • u + Complex.I • (z.im • u) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, ← mul_smul,
    mul_comm Complex.I, ← add_smul, Complex.re_add_im]

private theorem split_test (hf : LocallyIntegrableOn f Ω μ) (φ : 𝓓(Ω, ℂ)) :
    (∫ x, φ x • f x ∂μ) =
      (∫ x, (TestFunction.postcompCLM Complex.reCLM φ) x • f x ∂μ) +
      Complex.I • ∫ x, (TestFunction.postcompCLM Complex.imCLM φ) x • f x ∂μ := by
  have hi := integrable_test_smul hf (TestFunction.postcompCLM Complex.imCLM φ)
  have hr := integrable_test_smul hf (TestFunction.postcompCLM Complex.reCLM φ)
  have hi' : Integrable (fun x ↦ Complex.I • (TestFunction.postcompCLM Complex.imCLM φ) x • f x) μ := hi.smul Complex.I
  rw [← integral_smul, ← integral_add hr hi']
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ split_smul _ _)

/-- `st:fourier:cutoff-choices`, last assertion. The identity with real tests
is equivalent to the complex test identity with exactly the same sign. -/
theorem weakDeriv_iff_complex_tests (hf : LocallyIntegrableOn f Ω μ)
    (hg : LocallyIntegrableOn g Ω μ) :
    HasWeakDeriv μ Ω vs f g ↔
      ∀ φ : 𝓓(Ω, ℂ), (∫ x, φ x • g x ∂μ) =
        ((-1 : ℝ) ^ vs.length) • ∫ x, testD vs φ x • f x ∂μ := by
  constructor
  · intro h φ
    rw [split_test hg φ, split_test hf (testD vs φ),
      h.equation, h.equation, testD_postcomp, testD_postcomp,
      smul_add, smul_comm Complex.I]
  · intro h
    refine ⟨hf, hg, fun φ ↦ ?_⟩
    have ht := h (TestFunction.postcompCLM Complex.ofRealCLM φ)
    rw [testD_postcomp] at ht
    simpa only [TestFunction.postcompCLM_apply, Function.comp_apply,
      Complex.ofRealCLM_apply, Complex.coe_smul] using ht

end Curvature.Sobolev
