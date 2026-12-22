import Curvature.Calculus.Cutoff
import Curvature.Sobolev.WeakDerivative
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.Distribution

/-!
# Distributional derivatives and smooth multipliers on an open set

First part of `st:fm160-1:weak-calculus`. A function which is smooth on the open set only
multiplies tests, continuously for the test topology. On the tests supported in a fixed
compact set it agrees with a globally smooth function, and the iterated product estimate
bounds the seminorms. The dual operation satisfies the Leibniz rule, and distributional
derivatives in two directions commute. The last results identify the distributional
derivative of a locally integrable function with its weak derivative.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv
noncomputable section

namespace Curvature.Restart.Completed

open Sobolev

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Opens V} {a b : V → ℝ}

section Tests

/-- Multiplication of the tests supported in `K` by a globally smooth function. -/
def mulSupportedLM (hb : ContDiff ℝ ∞ b) (K : Compacts V) : 𝓓_{K}(V, ℝ) →ₗ[ℝ] 𝓓_{K}(V, ℝ) where
  toFun ψ := ⟨fun x => b x * ψ x,hb.mul ψ.contDiff,fun x hx => by
    change b x * ψ x = 0
    rw [show ψ x = 0 from ψ.zero_on_compl hx,mul_zero]⟩
  map_add' φ ψ := by
    ext x
    exact mul_add _ _ _
  map_smul' c ψ := by
    ext x
    exact mul_left_comm _ _ _

theorem mulSupportedLM_apply (hb : ContDiff ℝ ∞ b) (K : Compacts V) (ψ : 𝓓_{K}(V, ℝ)) (x : V) :
    mulSupportedLM hb K ψ x = b x * ψ x := rfl

/-- The product estimate for the seminorms, with the suprema of the coefficient over `K`. -/
theorem seminorm_mul_le (hb : ContDiff ℝ ∞ b) (K : Compacts V) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ (j : ℕ) (ψ : 𝓓_{K}(V, ℝ)),
      ContDiffMapSupportedIn.seminorm ℝ V ℝ ⊤ K j (mulSupportedLM hb K ψ) ≤
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i *
          ContDiffMapSupportedIn.seminorm ℝ V ℝ ⊤ K (j - i) ψ := by
  have h (i : ℕ) : ∃ C : ℝ, ∀ x ∈ (K : Set V), ‖iteratedFDeriv ℝ i b x‖ ≤ C :=
    K.isCompact.exists_bound_of_continuousOn
      (hb.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose C hC using h
  refine ⟨fun i => max (C i) 0,fun i => le_max_right _ _,fun j ψ => ?_⟩
  have hn : 0 ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * max (C i) 0 *
      ContDiffMapSupportedIn.seminorm ℝ V ℝ ⊤ K (j - i) ψ :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (apply_nonneg _ _)
  rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ hn]
  intro x hx
  refine (norm_iteratedFDeriv_mul_le hb ψ.contDiff x (by exact_mod_cast le_top)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hC i x hx).trans (le_max_left _ _))
    (Nat.cast_nonneg _)) (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))

/-- Continuity for the topology of the tests supported in `K`. -/
def mulSupported (hb : ContDiff ℝ ∞ b) (K : Compacts V) : 𝓓_{K}(V, ℝ) →L[ℝ] 𝓓_{K}(V, ℝ) where
  toLinearMap := mulSupportedLM hb K
  cont := show Continuous (mulSupportedLM hb K) by
    obtain ⟨C,hC,h⟩ := seminorm_mul_le hb K
    refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℝ V ℝ ⊤ K)
      (ContDiffMapSupportedIn.withSeminorms ℝ V ℝ ⊤ K) _ (.of_real fun j =>
        ⟨Finset.range (j + 1),∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i,fun ψ => ?_⟩)
    refine (h j ψ).trans ?_
    change _ ≤ (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i) *
      ((Finset.range (j + 1)).sup (ContDiffMapSupportedIn.seminorm ℝ V ℝ ⊤ K)) ψ
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (Seminorm.le_finset_sup_apply (Finset.mem_range.mpr ?_))
      (mul_nonneg (Nat.cast_nonneg _) (hC i))
    omega

/-- The product of a test with a function which is smooth on the open set. -/
def mulTest (ha : ContDiffOn ℝ ∞ a O) (ψ : 𝓓(O, ℝ)) : 𝓓(O, ℝ) :=
  ⟨fun x => a x * ψ x,by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · exact (ha.contDiffAt (O.isOpen.mem_nhds (ψ.tsupport_subset hx))).mul ψ.contDiff.contDiffAt
    · refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero],
    ψ.hasCompactSupport.mul_left,(tsupport_mul_subset_right).trans ψ.tsupport_subset⟩

@[simp] theorem mulTest_apply (ha : ContDiffOn ℝ ∞ a O) (ψ : 𝓓(O, ℝ)) (x : V) :
    mulTest ha ψ x = a x * ψ x := rfl

variable [FiniteDimensional ℝ V]

/-- On a compact subset the multiplier agrees with a globally smooth function. -/
theorem exists_global (ha : ContDiffOn ℝ ∞ a O) {K : Set V} (hK : IsCompact K) (h : K ⊆ O) :
    ∃ b : V → ℝ, ContDiff ℝ ∞ b ∧ EqOn b a K := by
  obtain ⟨χ,hχ,hc,_,h₁,hs⟩ := smooth_compact_cutoff O.isOpen hK h
  refine ⟨fun x => a x * χ x,(mulTest ha ⟨χ,hχ,hc,hs⟩).contDiff,fun x hx => ?_⟩
  change a x * χ x = a x
  rw [h₁ hx,Pi.one_apply,mul_one]

/-- Multiplication by a smooth function is continuous on the space of tests. -/
def mulTestCLM (ha : ContDiffOn ℝ ∞ a O) : 𝓓(O, ℝ) →L[ℝ] 𝓓(O, ℝ) :=
  TestFunction.limitCLM ℝ (mulTest ha)
    (fun K hK => (TestFunction.ofSupportedInCLM ℝ hK).comp
      (mulSupported (exists_global ha K.isCompact hK).choose_spec.1 K))
    (fun K hK ψ => by
      ext x
      change a x * ψ x = (exists_global ha K.isCompact hK).choose x * ψ x
      by_cases hx : x ∈ (K : Set V)
      · rw [(exists_global ha K.isCompact hK).choose_spec.2 hx]
      · rw [show ψ x = 0 from ψ.zero_on_compl hx,mul_zero,mul_zero])

@[simp] theorem mulTestCLM_apply (ha : ContDiffOn ℝ ∞ a O) (ψ : 𝓓(O, ℝ)) :
    mulTestCLM ha ψ = mulTest ha ψ := rfl

end Tests

section Distributions

theorem test_deriv (v : V) (ψ : 𝓓(O, ℝ)) (x : V) : (∂_{v} ψ : 𝓓(O, ℝ)) x = fderiv ℝ ψ x v :=
  testD_cons v [] ψ x

/-- Partial derivatives of a test in either order agree. -/
theorem test_comm (v w : V) (ψ : 𝓓(O, ℝ)) :
    (∂_{v} (∂_{w} ψ : 𝓓(O, ℝ)) : 𝓓(O, ℝ)) = ∂_{w} (∂_{v} ψ : 𝓓(O, ℝ)) := by
  ext x
  have hd (u : V) : (⇑(∂_{u} ψ : 𝓓(O, ℝ)) : V → ℝ) = fun y => fderiv ℝ ψ y u :=
    funext (test_deriv u ψ)
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ ψ) := ψ.contDiff.fderiv_right (by simp)
  have he (u u' : V) : fderiv ℝ (fun y => fderiv ℝ ψ y u) x u' = fderiv ℝ (fderiv ℝ ψ) x u' u := by
    rw [fderiv_clm_apply (h₂.differentiable (by simp) x) (differentiableAt_const u)]
    simp
  rw [test_deriv,test_deriv,hd,hd,he,he]
  exact (ψ.contDiff.contDiffAt.isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).eq v w

/-- Distributional derivatives commute. -/
theorem deriv_comm (v w : V) (T : 𝓓'(O, F)) :
    (∂_{v} (∂_{w} T : 𝓓'(O, F)) : 𝓓'(O, F)) = ∂_{w} (∂_{v} T : 𝓓'(O, F)) := by
  ext ψ
  simp only [Distribution.lineDerivOp_apply_apply,map_neg,neg_neg]
  rw [test_comm]

variable [FiniteDimensional ℝ V]

/-- The product of a distribution with a smooth function, `(aT)(ψ) = T(aψ)`. -/
def mulDist (ha : ContDiffOn ℝ ∞ a O) : 𝓓'(O, F) →L[ℝ] 𝓓'(O, F) :=
  (mulTestCLM ha).precompCompactConvergenceCLM F

@[simp] theorem mulDist_apply (ha : ContDiffOn ℝ ∞ a O) (T : 𝓓'(O, F)) (ψ : 𝓓(O, ℝ)) :
    mulDist ha T ψ = T (mulTest ha ψ) := rfl

omit [FiniteDimensional ℝ V] in
theorem smooth_partial (ha : ContDiffOn ℝ ∞ a O) (v : V) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ a x v) O :=
  (ha.fderiv_of_isOpen O.isOpen (by simp)).clm_apply contDiffOn_const

omit [FiniteDimensional ℝ V] in
/-- The Leibniz rule for tests, with a multiplier which is smooth on the open set. -/
theorem test_leibniz (ha : ContDiffOn ℝ ∞ a O) (v : V) (ψ : 𝓓(O, ℝ)) :
    (∂_{v} (mulTest ha ψ) : 𝓓(O, ℝ)) =
      mulTest (smooth_partial ha v) ψ + mulTest ha (∂_{v} ψ : 𝓓(O, ℝ)) := by
  ext x
  change (∂_{v} (mulTest ha ψ) : 𝓓(O, ℝ)) x =
    fderiv ℝ a x v * ψ x + a x * (∂_{v} ψ : 𝓓(O, ℝ)) x
  rw [test_deriv,test_deriv]
  by_cases hx : x ∈ tsupport ψ
  · have h₁ := ((ha.contDiffAt (O.isOpen.mem_nhds (ψ.tsupport_subset hx))).differentiableAt
      (by simp)).hasFDerivAt
    have h₂ := (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
    have h := (h₁.mul h₂).fderiv
    change fderiv ℝ (fun y => a y * ψ y) x v = _
    rw [show (fun y => a y * ψ y) = a * ⇑ψ from rfl,h]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  · have hz : (⇑(mulTest ha ψ) : V → ℝ) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      rw [mulTest_apply,image_eq_zero_of_notMem_tsupport hy,mul_zero]
    have hz' : (⇑ψ : V → ℝ) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hz.fderiv_eq,hz'.fderiv_eq,image_eq_zero_of_notMem_tsupport hx]
    simp

/-- The distributional Leibniz rule for a smooth real scalar. -/
theorem leibniz (ha : ContDiffOn ℝ ∞ a O) (v : V) (T : 𝓓'(O, F)) :
    (∂_{v} (mulDist ha T) : 𝓓'(O, F)) =
      mulDist (smooth_partial ha v) T + mulDist ha (∂_{v} T : 𝓓'(O, F)) := by
  ext ψ
  change (∂_{v} (mulDist ha T) : 𝓓'(O, F)) ψ =
    mulDist (smooth_partial ha v) T ψ + mulDist ha (∂_{v} T : 𝓓'(O, F)) ψ
  simp only [Distribution.lineDerivOp_apply_apply,mulDist_apply,map_neg]
  have h := test_leibniz ha v ψ
  have he : mulTest ha (∂_{v} ψ : 𝓓(O, ℝ)) =
      ∂_{v} (mulTest ha ψ) - mulTest (smooth_partial ha v) ψ := eq_sub_of_add_eq' h.symm
  have hn : mulTest ha (-(∂_{v} ψ : 𝓓(O, ℝ))) = -mulTest ha (∂_{v} ψ : 𝓓(O, ℝ)) := by
    ext x
    exact mul_neg _ _
  rw [he,map_sub]
  abel

end Distributions

section Functions

variable [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V} {f g : V → F}

/-- The distribution of a locally integrable function. -/
def ofFunction (μ : Measure V) (O : Opens V) (f : V → F) : 𝓓'(O, F) :=
  (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ f : 𝓓(O, ℝ) →L[ℝ] F)

theorem ofFunction_apply (hf : LocallyIntegrableOn f O μ) (ψ : 𝓓(O, ℝ)) :
    ofFunction μ O f ψ = ∫ x, ψ x • f x ∂μ :=
  TestFunction.integralAgainstBilinCLM_eq_integral hf

/-- The weak derivative is the distributional one. -/
theorem weakDeriv_iff (hf : LocallyIntegrableOn f O μ) (hg : LocallyIntegrableOn g O μ) (v : V) :
    HasWeakDeriv μ O [v] f g ↔ (∂_{v} (ofFunction μ O f) : 𝓓'(O, F)) = ofFunction μ O g := by
  have he (ψ : 𝓓(O, ℝ)) : (∂_{v} (ofFunction μ O f) : 𝓓'(O, F)) ψ =
      -∫ x, testD [v] ψ x • f x ∂μ := by
    rw [Distribution.lineDerivOp_apply_apply,map_neg,ofFunction_apply hf]
    rfl
  constructor
  · intro h
    ext ψ
    rw [he,ofFunction_apply hg,h.equation ψ]
    simp
  · intro h
    refine ⟨hf,hg,fun ψ => ?_⟩
    have := DFunLike.congr_fun h ψ
    rw [he,ofFunction_apply hg] at this
    rw [← this]
    simp

/-- On functions the product is the pointwise product. -/
theorem mulDist_ofFunction [FiniteDimensional ℝ V] (ha : ContDiffOn ℝ ∞ a O)
    (hf : LocallyIntegrableOn f O μ) (haf : LocallyIntegrableOn (fun x => a x • f x) O μ) :
    mulDist ha (ofFunction μ O f) = ofFunction μ O (fun x => a x • f x) := by
  ext ψ
  rw [mulDist_apply,ofFunction_apply hf,ofFunction_apply haf]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mulTest_apply,smul_smul,mul_comm]

end Functions

end Curvature.Restart.Completed
