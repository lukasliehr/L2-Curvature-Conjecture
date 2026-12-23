import Curvature.Restart.Completed.Distributions

/-!
# Smooth multipliers on real or complex tests

For Lemma `st:fm113-1:distribution-rules`. A function which is smooth on the
open set only multiplies the tests with values in `ℝ` or `ℂ`. On tests with
support in a fixed compact set it agrees with a globally smooth function,
and the Leibniz formula bounds each seminorm of the product. Hence the
multiplication is continuous for the test topology. The partial derivatives
of a test commute and satisfy the product rule.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv
noncomputable section

namespace Curvature.Optical.ScreenRules

open Sobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Opens V}
    {𝕜 : Type*} [RCLike 𝕜] {a b : V → 𝕜}

/-- Multiplication of the tests supported in `K` by a globally smooth function. -/
def supportedLM (hb : ContDiff ℝ ∞ b) (K : Compacts V) : 𝓓_{K}(V, 𝕜) →ₗ[𝕜] 𝓓_{K}(V, 𝕜) where
  toFun ψ := ⟨fun x => b x * ψ x,hb.mul ψ.contDiff,fun x hx => by
    change b x * ψ x = 0
    rw [show ψ x = 0 from ψ.zero_on_compl hx,mul_zero]⟩
  map_add' φ ψ := by
    ext x
    exact mul_add _ _ _
  map_smul' c ψ := by
    ext x
    exact mul_left_comm _ _ _

/-- The Leibniz bound for each seminorm, with the suprema of the multiplier over `K`. -/
theorem supported_bound (hb : ContDiff ℝ ∞ b) (K : Compacts V) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ (j : ℕ) (ψ : 𝓓_{K}(V, 𝕜)),
      ContDiffMapSupportedIn.seminorm 𝕜 V 𝕜 ⊤ K j (supportedLM hb K ψ) ≤
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i *
          ContDiffMapSupportedIn.seminorm 𝕜 V 𝕜 ⊤ K (j - i) ψ := by
  have h (i : ℕ) : ∃ C : ℝ, ∀ x ∈ (K : Set V), ‖iteratedFDeriv ℝ i b x‖ ≤ C :=
    K.isCompact.exists_bound_of_continuousOn
      (hb.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose C hC using h
  refine ⟨fun i => max (C i) 0,fun i => le_max_right _ _,fun j ψ => ?_⟩
  have hn : 0 ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * max (C i) 0 *
      ContDiffMapSupportedIn.seminorm 𝕜 V 𝕜 ⊤ K (j - i) ψ :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (apply_nonneg _ _)
  rw [ContDiffMapSupportedIn.seminorm_top_le_iff 𝕜 hn]
  intro x hx
  refine (norm_iteratedFDeriv_mul_le hb ψ.contDiff x (by exact_mod_cast le_top)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hC i x hx).trans (le_max_left _ _))
    (Nat.cast_nonneg _)) (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top 𝕜)
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))

/-- Continuity for the topology of the tests supported in `K`. -/
def supportedCLM (hb : ContDiff ℝ ∞ b) (K : Compacts V) : 𝓓_{K}(V, 𝕜) →L[𝕜] 𝓓_{K}(V, 𝕜) where
  toLinearMap := supportedLM hb K
  cont := show Continuous (supportedLM hb K) by
    obtain ⟨C,hC,h⟩ := supported_bound hb K
    refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms 𝕜 V 𝕜 ⊤ K)
      (ContDiffMapSupportedIn.withSeminorms 𝕜 V 𝕜 ⊤ K) _ (.of_real fun j =>
        ⟨Finset.range (j + 1),∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i,fun ψ => ?_⟩)
    refine (h j ψ).trans ?_
    change _ ≤ (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i) *
      ((Finset.range (j + 1)).sup (ContDiffMapSupportedIn.seminorm 𝕜 V 𝕜 ⊤ K)) ψ
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (Seminorm.le_finset_sup_apply (Finset.mem_range.mpr ?_))
      (mul_nonneg (Nat.cast_nonneg _) (hC i))
    omega

/-- The product `aφ` of a test with a function which is smooth on the open set. -/
def times (ha : ContDiffOn ℝ ∞ a Ω) (φ : 𝓓(Ω, 𝕜)) : 𝓓(Ω, 𝕜) :=
  ⟨fun x => a x * φ x,by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · exact (ha.contDiffAt (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))).mul φ.contDiff.contDiffAt
    · refine contDiffAt_const (c := (0:𝕜)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero],
    φ.hasCompactSupport.mul_left,(tsupport_mul_subset_right).trans φ.tsupport_subset⟩

@[simp] theorem times_apply (ha : ContDiffOn ℝ ∞ a Ω) (φ : 𝓓(Ω, 𝕜)) (x : V) :
    times ha φ x = a x * φ x := rfl

/-- The support of the product lies in the support of the test. -/
theorem times_support (ha : ContDiffOn ℝ ∞ a Ω) (φ : 𝓓(Ω, 𝕜)) :
    tsupport (times ha φ) ⊆ tsupport φ := tsupport_mul_subset_right

theorem partial_apply (v : V) (φ : 𝓓(Ω, 𝕜)) (x : V) :
    (∂_{v} φ : 𝓓(Ω, 𝕜)) x = fderiv ℝ φ x v := testD_cons v [] φ x

/-- Partial derivatives of a test in either order agree. -/
theorem partial_comm (v w : V) (φ : 𝓓(Ω, 𝕜)) :
    (∂_{v} (∂_{w} φ : 𝓓(Ω, 𝕜)) : 𝓓(Ω, 𝕜)) = ∂_{w} (∂_{v} φ : 𝓓(Ω, 𝕜)) := by
  ext x
  have hd (u : V) : (⇑(∂_{u} φ : 𝓓(Ω, 𝕜)) : V → 𝕜) = fun y => fderiv ℝ φ y u :=
    funext (partial_apply u φ)
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ φ) := φ.contDiff.fderiv_right (by simp)
  have he (u u' : V) : fderiv ℝ (fun y => fderiv ℝ φ y u) x u' = fderiv ℝ (fderiv ℝ φ) x u' u := by
    rw [fderiv_clm_apply (h₂.differentiable (by simp) x) (differentiableAt_const u)]
    simp
  rw [partial_apply,partial_apply,hd,hd,he,he]
  exact (φ.contDiff.contDiffAt.isSymmSndFDerivAt
    (by simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).eq v w

theorem smooth_partial (ha : ContDiffOn ℝ ∞ a Ω) (v : V) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ a x v) Ω :=
  (ha.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const

/-- The product rule for a test and a multiplier which is smooth on the open set. -/
theorem partial_times (ha : ContDiffOn ℝ ∞ a Ω) (v : V) (φ : 𝓓(Ω, 𝕜)) :
    (∂_{v} (times ha φ) : 𝓓(Ω, 𝕜)) =
      times (smooth_partial ha v) φ + times ha (∂_{v} φ : 𝓓(Ω, 𝕜)) := by
  ext x
  change (∂_{v} (times ha φ) : 𝓓(Ω, 𝕜)) x =
    fderiv ℝ a x v * φ x + a x * (∂_{v} φ : 𝓓(Ω, 𝕜)) x
  rw [partial_apply,partial_apply]
  by_cases hx : x ∈ tsupport φ
  · have h₁ := ((ha.contDiffAt (Ω.isOpen.mem_nhds (φ.tsupport_subset hx))).differentiableAt
      (by simp)).hasFDerivAt
    have h₂ := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have h := (h₁.mul h₂).fderiv
    change fderiv ℝ (fun y => a y * φ y) x v = _
    rw [show (fun y => a y * φ y) = a * ⇑φ from rfl,h]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  · have hz : (⇑(times ha φ) : V → 𝕜) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      rw [times_apply,image_eq_zero_of_notMem_tsupport hy,mul_zero]
    have hz' : (⇑φ : V → 𝕜) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hz.fderiv_eq,hz'.fderiv_eq,image_eq_zero_of_notMem_tsupport hx]
    simp

variable [FiniteDimensional ℝ V]

/-- On a compact subset the multiplier agrees with a globally smooth function. -/
theorem global_multiplier (ha : ContDiffOn ℝ ∞ a Ω) {K : Set V} (hK : IsCompact K) (h : K ⊆ Ω) :
    ∃ b : V → 𝕜, ContDiff ℝ ∞ b ∧ EqOn b a K := by
  obtain ⟨χ,hχ,hc,_,h₁,hs⟩ := smooth_compact_cutoff Ω.isOpen hK h
  let χ' : 𝓓(Ω, 𝕜) := ⟨fun x => χ x • (1:𝕜),hχ.smul contDiff_const,
    hc.smul_right (f' := fun _ => (1:𝕜)),(tsupport_smul_subset_left χ fun _ => (1:𝕜)).trans hs⟩
  refine ⟨fun x => a x * χ x • (1:𝕜),(times ha χ').contDiff,fun x hx => ?_⟩
  change a x * χ x • (1:𝕜) = a x
  rw [h₁ hx,Pi.one_apply,one_smul,mul_one]

/-- Multiplication by a smooth function is continuous on the space of tests. -/
def timesCLM (ha : ContDiffOn ℝ ∞ a Ω) : 𝓓(Ω, 𝕜) →L[𝕜] 𝓓(Ω, 𝕜) :=
  TestFunction.limitCLM 𝕜 (times ha)
    (fun K hK => (TestFunction.ofSupportedInCLM 𝕜 hK).comp
      (supportedCLM (global_multiplier ha K.isCompact hK).choose_spec.1 K))
    (fun K hK ψ => by
      ext x
      change a x * ψ x = (global_multiplier ha K.isCompact hK).choose x * ψ x
      by_cases hx : x ∈ (K : Set V)
      · rw [(global_multiplier ha K.isCompact hK).choose_spec.2 hx]
      · rw [show ψ x = 0 from ψ.zero_on_compl hx,mul_zero,mul_zero])

@[simp] theorem timesCLM_apply (ha : ContDiffOn ℝ ∞ a Ω) (φ : 𝓓(Ω, 𝕜)) :
    timesCLM ha φ = times ha φ := rfl

end Curvature.Optical.ScreenRules
