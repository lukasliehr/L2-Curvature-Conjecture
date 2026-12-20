import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Weak derivatives on an open set

A field is given by an ambient representative. Only its class for the restricted
measure enters the equation. Tests are defined on the ambient space and have
compact closed support inside the open set, so their derivatives are tests too.
-/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions LineDeriv ContDiff

namespace Curvature.Sobolev

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens V} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compose real directional derivatives of a test in the displayed order. -/
def testD : List V → 𝓓(Ω, E) → 𝓓(Ω, E)
  | [], φ => φ
  | v :: vs, φ => ∂_{v} (testD vs φ)

@[simp] theorem testD_nil (φ : 𝓓(Ω, E)) : testD [] φ = φ := rfl

theorem testD_cons (v : V) (vs : List V) (φ : 𝓓(Ω, E)) (x : V) :
    testD (v :: vs) φ x = fderiv ℝ (testD vs φ) x v := by
  rw [testD, TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
      TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ le_top]

theorem testD_append (vs ws : List V) (φ : 𝓓(Ω, E)) :
    testD (vs ++ ws) φ = testD vs (testD ws φ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.cons_append, testD, ih, testD]

variable [MeasurableSpace V] {μ : Measure V} {f f' g g' u : V → E}

/-- The global test integral agrees with the restricted one. -/
theorem test_integral_eq (φ : 𝓓(Ω, ℝ)) (f : V → E) (μ : Measure V) :
    ∫ x in (Ω : Set V), φ x • f x ∂μ = ∫ x, φ x • f x ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from fun hx' ↦ hx (φ.tsupport_subset hx')), zero_smul]

/-- The weak equation is independent of all values off the open set. -/
theorem test_integral_congr (φ : 𝓓(Ω, ℝ)) (hf : f =ᵐ[μ.restrict Ω] f') :
    ∫ x, φ x • f x ∂μ = ∫ x, φ x • f' x ∂μ := by
  rw [← test_integral_eq φ f μ, ← test_integral_eq φ f' μ]
  apply integral_congr_ae
  filter_upwards [hf] with x hx using by rw [hx]

/-- Local integrability is enough for the ordinary Bochner test integrals.
Their integrability is proved on the compact support of the scalar test. -/
theorem integrable_test_smul [OpensMeasurableSpace V]
    (hf : LocallyIntegrableOn f Ω μ) (φ : 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ φ x • f x) μ := by
  have hs : Function.support (fun x ↦ φ x • f x) ⊆ tsupport φ := by
    apply Function.support_subset_iff'.mpr
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  have hk : Integrable f (μ.restrict (tsupport φ)) :=
    hf.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport
  exact hk.smul_of_top_right
    (φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport _)

/-- `st:fourier:conventions` (5). Ordered lists include the empty list
and repeated directions. For Euclidean derivatives use volume as `μ`. -/
structure HasWeakDeriv (μ : Measure V) (Ω : Opens V) (vs : List V) (f g : V → E) : Prop where
  source : LocallyIntegrableOn f Ω μ
  target : LocallyIntegrableOn g Ω μ
  equation : ∀ φ : 𝓓(Ω, ℝ), (∫ x, φ x • g x ∂μ) =
    ((-1 : ℝ) ^ vs.length) • ∫ x, testD vs φ x • f x ∂μ

variable {vs ws : List V}

theorem HasWeakDeriv.congr (h : HasWeakDeriv μ Ω vs f g)
    (hf : f =ᵐ[μ.restrict Ω] f') (hg : g =ᵐ[μ.restrict Ω] g') :
    HasWeakDeriv μ Ω vs f' g' := by
  refine ⟨h.source.congr hf, h.target.congr hg, fun φ ↦ ?_⟩
  rw [← test_integral_congr φ hg, ← test_integral_congr _ hf, h.equation φ]

theorem HasWeakDeriv.refl (hf : LocallyIntegrableOn f Ω μ) :
    HasWeakDeriv μ Ω [] f f := by
  exact ⟨hf, hf, fun φ ↦ by simp⟩

theorem HasWeakDeriv.append (h : HasWeakDeriv μ Ω vs f g) (k : HasWeakDeriv μ Ω ws g u) :
    HasWeakDeriv μ Ω (vs ++ ws) f u := by
  refine ⟨h.source, k.target, fun φ ↦ ?_⟩
  rw [k.equation φ, h.equation, testD_append, List.length_append, add_comm, pow_add, mul_smul]

section Separation
variable [BorelSpace V] [FiniteDimensional ℝ V] [CompleteSpace E]

/-- `st:fourier:test-separation`, original Borel measure. -/
theorem test_separation (hf : LocallyIntegrableOn f Ω μ)
    (h : ∀ φ : 𝓓(Ω, ℝ), (∫ x in (Ω : Set V), φ x • f x ∂μ) = 0) :
    f =ᵐ[μ.restrict Ω] 0 := by
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).mpr
  apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf
  intro φ hd hc hs
  have he := h ⟨φ, hd, hc, hs⟩
  rw [test_integral_eq] at he
  exact he

theorem test_separation_compact
    (hf : ∀ K : Set V, K ⊆ Ω → IsCompact K → IntegrableOn f K μ)
    (h : ∀ φ : 𝓓(Ω, ℝ), (∫ x in (Ω : Set V), φ x • f x ∂μ) = 0) :
    f =ᵐ[μ.restrict Ω] 0 :=
  test_separation ((locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr hf) h

/-- Weak derivatives of any fixed order are unique as restricted a.e. classes. -/
theorem HasWeakDeriv.unique (h : HasWeakDeriv μ Ω vs f g) (k : HasWeakDeriv μ Ω vs f u) :
    g =ᵐ[μ.restrict Ω] u := by
  have hz : (g - u) =ᵐ[μ.restrict Ω] 0 := by
    refine test_separation (h.target.sub k.target) fun φ ↦ ?_
    rw [test_integral_eq]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (integrable_test_smul h.target φ) (integrable_test_smul k.target φ),
      h.equation φ, k.equation φ, sub_self]
  filter_upwards [hz] with x hx using sub_eq_zero.mp hx

theorem weakDeriv_nil_iff :
    HasWeakDeriv μ Ω [] f g ↔ LocallyIntegrableOn f Ω μ ∧ f =ᵐ[μ.restrict Ω] g :=
  ⟨fun h ↦ ⟨h.source, (HasWeakDeriv.refl h.source).unique h⟩,
    fun ⟨hf, h⟩ ↦ (HasWeakDeriv.refl hf).congr Filter.EventuallyEq.rfl h⟩

end Separation

/-- A classical first derivative on an open set gives the weak derivative.
No differentiability or integrability near the boundary is assumed. -/
theorem hasWeakDeriv_of_contDiffOn [BorelSpace V] [FiniteDimensional ℝ V]
    [μ.IsAddHaarMeasure] (hf : ContDiffOn ℝ 1 f Ω) (v : V) :
    HasWeakDeriv μ Ω [v] f (fun x ↦ fderiv ℝ f x v) := by
  have hdf : ContinuousOn (fun x ↦ fderiv ℝ f x v) Ω :=
    (hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  have hi : LocallyIntegrableOn f Ω μ := hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hi' : LocallyIntegrableOn (fun x ↦ fderiv ℝ f x v) Ω μ :=
    hdf.locallyIntegrableOn Ω.isOpen.measurableSet
  refine ⟨hi, hi', fun φ ↦ ?_⟩
  have hφ : Integrable (fun x ↦ fderiv ℝ φ x v • f x) μ := by
    simpa only [testD_cons, testD_nil] using integrable_test_smul hi (testD [v] φ)
  simp only [List.length_singleton, pow_one, neg_smul, one_smul, testD_cons, testD_nil]
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hφ
    (integrable_test_smul hi' φ) (integrable_test_smul hi φ)
  · intro x _
    exact φ.contDiff.differentiable (by simp) x
  · intro x hx
    exact (hf.differentiableOn one_ne_zero).differentiableAt
      (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))

end Curvature.Sobolev
