import Curvature.Sobolev.OpenTests
import Curvature.Sobolev.Directional
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Differentiating a mollification

Part 1, Lemma 4.19 (`sc:fourier:density`), part (c). Ordered direction
lists include the multi-index lists and the empty list. The support
conclusion uses the essential support of the input class.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Topology Distributions Convolution

namespace Curvature.Sobolev

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E}

/-- A first derivative of the translated test is integrable against
the locally integrable input, even as an operator-valued function. -/
theorem derivative_kernel (κ : V → ℝ) (hk : HasCompactSupport κ)
    (hs : ContDiff ℝ ∞ κ) (hf : LocallyIntegrable f) (x v : V) :
    fderiv ℝ (fun z ↦ ∫ y, κ (z-y) • f y) x v =
      ∫ y, fderiv ℝ κ (x-y) v • f y := by
  let L : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hd := hk.hasFDerivAt_convolution_right L hf (hs.of_le (by simp)) x
  have hi := (hk.fderiv ℝ).convolutionExists_right (L.precompR V) hf
    (hs.continuous_fderiv (by simp)) x
  change fderiv ℝ (f ⋆[L, volume] κ) x v = _
  rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi]
  rfl

theorem directional_convolve_test (κ : 𝓓((⊤ : Opens V), ℝ)) (hf : LocallyIntegrable f)
    (vs : List V) :
    directional vs (fun z ↦ ∫ y, κ (z-y) • f y) =
      fun x ↦ ∫ y, testD vs κ (x-y) • f y := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [directional, ih]
    funext x
    rw [derivative_kernel (testD vs κ) (testD vs κ).hasCompactSupport (testD vs κ).contDiff hf]
    simp only [testD_cons]

namespace Mollifier

variable [CompleteSpace E] (ρ : Mollifier V) {δ : ℝ} (hδ : 0 < δ)

theorem contDiff_convolve (hf : LocallyIntegrable f) : ContDiff ℝ ∞ (ρ.convolve hδ f) :=
  (ρ.dilate hδ).compact.contDiff_convolution_right
    (ContinuousLinearMap.lsmul (E := E) ℝ ℝ).flip hf (ρ.dilate hδ).smooth

theorem directional_convolve (hf : LocallyIntegrable f) (vs : List V) (x : V) :
    directional vs (ρ.convolve hδ f) x =
      ∫ y, directional vs (ρ.dilate hδ).density (x-y) • f y := by
  let κ : 𝓓((⊤ : Opens V), ℝ) :=
    ⟨(ρ.dilate hδ).density, (ρ.dilate hδ).smooth, (ρ.dilate hδ).compact, subset_univ _⟩
  have he := directional_convolve_test κ hf vs
  rw [← directional_testD] at he
  exact congrFun he x

theorem compact_convolve (hf : HasCompactSupport f) : HasCompactSupport (ρ.convolve hδ f) :=
  hf.convolution (ContinuousLinearMap.lsmul (E := E) ℝ ℝ).flip (ρ.dilate hδ).compact

theorem kernel_support (x : V) :
    tsupport (fun y ↦ (ρ.dilate hδ).density (x-y)) ⊆ closedBall x (δ * ρ.radius) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  have h : x-y ∈ tsupport (ρ.dilate hδ).density := subset_closure hy
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  simpa only [mem_closedBall, dist_zero_right, dilate] using (ρ.dilate hδ).support h

/-- The empty essential support yields a zero convolution everywhere. -/
theorem convolve_zero_of_disjoint {x : V}
    (ho : Disjoint (closedBall x (δ * ρ.radius)) (essSupport volume ⊤ f)) :
    ρ.convolve hδ f x = 0 := by
  have he : f =ᵐ[volume.restrict (closedBall x (δ * ρ.radius))] 0 := by
    refine (ae_zero_off_essSupport (f := f) (Ω := ⊤) (μ := volume)).filter_mono
      (ae_mono (Measure.restrict_mono ?_ le_rfl))
    exact fun y hy ↦ ⟨mem_univ _, fun h ↦ disjoint_left.mp ho hy h⟩
  apply integral_eq_zero_of_ae
  filter_upwards [(ae_restrict_iff' measurableSet_closedBall).mp he] with y hy
  by_cases h : y ∈ closedBall x (δ * ρ.radius)
  · simp [hy h]
  · have hz := image_eq_zero_of_notMem_tsupport
      (show y ∉ tsupport (fun z ↦ (ρ.dilate hδ).density (x-z)) from
        fun hm ↦ h (ρ.kernel_support hδ x hm))
    simp [hz]

theorem convolve_support :
    Function.support (ρ.convolve hδ f) ⊆ cthickening (δ * ρ.radius) (essSupport volume ⊤ f) := by
  intro x hx
  by_contra h
  apply hx
  apply ρ.convolve_zero_of_disjoint hδ
  rw [disjoint_left]
  intro y hy hmem
  exact h (closedBall_subset_cthickening hmem _ (by rwa [mem_closedBall, dist_comm]))

end Mollifier
end Curvature.Sobolev
