import Curvature.Measure.Mollifier.Smooth

/-!
# Testing weak derivatives against the translated mollifier

Part 1, Lemma 4.19 (`sc:fourier:density`), part (d). We first prove the
identity for arbitrary finite lists of directions, with the precise support
condition needed to localize in an open domain. Both signs have degree
equal to the length of the list.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Topology Distributions

namespace Curvature.Sobolev

section
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directional_contDiff {f : V → E} (hf : ContDiff ℝ ∞ f) (vs : List V) :
    ContDiff ℝ ∞ (directional vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih =>
    rw [directional]
    exact (ih.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

theorem directional_affine {κ : V → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (vs : List V) (x : V) (c : ℝ) :
    directional vs (fun z ↦ κ (x + c • z)) =
      fun y ↦ c ^ vs.length * directional vs κ (x + c • y) := by
  induction vs with
  | nil => simp [directional]
  | cons v vs ih =>
    rw [directional, ih]
    funext y
    have h := (((directional_contDiff hκ vs).differentiable (by simp)
      (x + c • y)).hasFDerivAt.comp y (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul c).const_add x
        )).const_mul (c ^ vs.length)
    rw [show (fun z ↦ c ^ vs.length * directional vs κ (x + c • z)) =
      (fun z ↦ c ^ vs.length * ((directional vs κ) ∘ (fun u ↦ x + (c • id) u)) z) from rfl,
      h.fderiv]
    simp [directional, pow_succ, mul_assoc]

theorem directional_congr {f g : V → E} {x : V} (h : f =ᶠ[𝓝 x] g) (vs : List V) :
    directional vs f =ᶠ[𝓝 x] directional vs g := by
  induction vs with
  | nil => exact h
  | cons v vs ih =>
    rw [directional, directional]
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy using by rw [hy]

end

namespace Mollifier

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Opens V} {f g : V → E} {vs : List V} (ρ : Mollifier V) {δ : ℝ} (hδ : 0 < δ)
    {x : V}

/-- A real test on the given open set. -/
noncomputable def kernelTest (hx : closedBall x (δ * ρ.radius) ⊆ Ω) : 𝓓(Ω, ℝ) :=
  ⟨fun y ↦ (ρ.dilate hδ).density (x-y),
    (ρ.dilate hδ).smooth.comp (contDiff_const.sub contDiff_id),
    (ρ.dilate hδ).compact.comp_homeomorph (Homeomorph.subLeft x),
    (ρ.kernel_support hδ x).trans hx⟩

omit [CompleteSpace E] in
theorem integrable_kernel (hx : closedBall x (δ * ρ.radius) ⊆ Ω)
    (hf : LocallyIntegrableOn f Ω) :
    Integrable (fun y ↦ (ρ.dilate hδ).density (x-y) • f y) :=
  integrable_test_smul hf (ρ.kernelTest hδ hx)

/-- The weak equation computes a convolution with a differentiated
kernel. At this stage no differentiability of the convolution is needed. -/
theorem convolve_weak (hx : closedBall x (δ * ρ.radius) ⊆ Ω)
    (h : HasWeakDeriv volume Ω vs f g) :
    ρ.convolve hδ g x = ∫ y, directional vs (ρ.dilate hδ).density (x-y) • f y := by
  let φ := ρ.kernelTest hδ hx
  have he := h.equation φ
  have hd : (testD vs φ : V → ℝ) =
      fun y ↦ (-1:ℝ) ^ vs.length * directional vs (ρ.dilate hδ).density (x-y) := by
    rw [← directional_testD]
    simpa only [neg_one_smul, ← sub_eq_add_neg] using!
      directional_affine (ρ.dilate hδ).smooth vs x (-1)
  simp_rw [hd, mul_smul] at he
  rw [integral_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at he
  exact he

theorem weak_derivative_global (h : HasWeakDeriv volume ⊤ vs f g) (x : V) :
    directional vs (ρ.convolve hδ f) x = ρ.convolve hδ g x := by
  rw [ρ.directional_convolve hδ (locallyIntegrableOn_univ.mp h.source),
    ρ.convolve_weak hδ (subset_univ _) h]

end Mollifier
end Curvature.Sobolev
