import Curvature.DivCurl.Vacuum

/-!
# Changing the chart of an ambient derivative along a hypersurface

For Lemma 135.7 (`st:fm206-1:boundary-geometry`) we need to use the same
ambient chart for all points of a surface patch. Differentiating the
moving chart differential adds a Hessian term. This is precisely the
term in the transformation law for the Christoffel symbols.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open Chart Atlas

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem Chart.MetricPullbackOn.along_change [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {φ : E → F} {G : E → Form E} {H : F → Form F} {s U : Set E} {V : Set F}
    (P : MetricPullbackOn φ G H s U V) {f A : W → E} {B : W → F} {x : W}
    (hx : f x ∈ s) (hf : DifferentiableAt ℝ f x) (hA : DifferentiableAt ℝ A x)
    (he : (fun y => fderiv ℝ φ (f y) (A y)) =ᶠ[𝓝 x] B) (u : W) :
    fderiv ℝ φ (f x) (fderiv ℝ A x u + christoffel G (f x) (fderiv ℝ f x u) (A x)) =
      fderiv ℝ B x u + christoffel H (φ (f x))
        (fderiv ℝ φ (f x) (fderiv ℝ f x u)) (B x) := by
  have hd := ((P.contDiffAt_fderiv hx).differentiableAt (by simp)).hasFDerivAt
  have hm := (hd.comp x hf.hasFDerivAt).clm_apply hA.hasFDerivAt
  simp only [Function.comp_apply] at hm
  rw [← he.fderiv_eq (𝕜 := ℝ), ← he.self_of_nhds, hm.fderiv, map_add,
    P.christoffel_map hx]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, add_assoc]

namespace DivCurl.MaximalVacuum

variable {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)
    {p : M} {χ : OpenPartialHomeomorph M E} {a : N}

local notation "I" => 𝓘(ℝ, E)

/-- Image of the hypersurface in the given extended ambient coordinates. -/
def position (J : ModelWithCorners ℝ F K) (j : M → N) (χ : OpenPartialHomeomorph M E)
    (a : N) : E → F := extChartAt J a ∘ j ∘ χ.symm

def normalCoord (J : ModelWithCorners ℝ F K) {j : M → N}
    (T : ∀ p : M, TangentSpace J (j p)) (χ : OpenPartialHomeomorph M E)
    (a : N) (y : E) : F := chartD J a (j (χ.symm y)) (T (χ.symm y))

variable (J j) in
def patch (χ : OpenPartialHomeomorph M E) (a : N) : Set E :=
  χ.target ∩ χ.symm ⁻¹' (j ⁻¹' (extChartAt J a).source)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedSpace ℝ E] [ChartedSpace E M]
    [IsManifold J ∞ N] in
theorem position_apply (hp : p ∈ χ.source) :
    position J j χ a (χ p) = extChartAt J a (j p) := by
  simp only [position, Function.comp_apply, χ.left_inv hp]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedSpace ℝ E] [ChartedSpace E M]
    [IsManifold J ∞ N] in
theorem normalCoord_apply (hp : p ∈ χ.source) :
    normalCoord J T χ a (χ p) = chartD J a (j p) (T p) := by
  rw [normalCoord, χ.left_inv hp]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [NormedSpace ℝ E] [ChartedSpace E M]
    [IsManifold J ∞ N] in
theorem mem_patch (hp : p ∈ χ.source) (ha : j p ∈ (extChartAt J a).source) :
    χ p ∈ patch J j χ a :=
  ⟨χ.map_source hp, by simp only [mem_preimage, χ.left_inv hp]; exact ha⟩

include h in
theorem patch_open (χ : OpenPartialHomeomorph M E) (a : N) : IsOpen (patch J j χ a) :=
  χ.isOpen_inter_preimage_symm ((isOpen_extChartAt_source a).preimage h.smooth.continuous)

include h in
theorem position_smooth (hχ : χ ∈ maximalAtlas I ∞ M) (a : N) :
    ContDiffOn ℝ ∞ (position J j χ a) (patch J j χ a) := by
  have hc : ContMDiffOn J 𝓘(ℝ, F) ∞ (extChartAt J a) (extChartAt J a).source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  exact contMDiffOn_iff_contDiffOn.mp (hc.comp (h.smooth.comp_contMDiffOn
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left)) inter_subset_right)

include h in
theorem normalCoord_smooth (hχ : χ ∈ maximalAtlas I ∞ M) (a : N) :
    ContDiffOn ℝ ∞ (normalCoord J T χ a) (patch J j χ a) :=
  contMDiffOn_iff_contDiffOn.mp ((h.normal_smooth a).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left) inter_subset_right)

include h in
theorem position_deriv (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ha : j p ∈ (extChartAt J a).source) (v : TangentSpace I p) :
    fderiv ℝ (position J j χ a) (χ p) (differential hχ hp v) =
      chartD J a (j p) (mfderiv I J j p v) := by
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have hc : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J a) (j p) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source J])
  have hj := h.smooth.mdifferentiable (by simp)
  have he := mfderiv_comp (χ p)
    (show MDifferentiableAt I 𝓘(ℝ, F) (extChartAt J a ∘ j) (χ.symm (χ p)) by
      rw [χ.left_inv hp]
      exact hc.comp p (hj p)) hd
  rw [mfderiv_eq_fderiv, χ.left_inv hp, mfderiv_comp _ hc (hj p)] at he
  have hv := DFunLike.congr_fun he (differential hχ hp v)
  change fderiv ℝ (position J j χ a) (χ p) _ =
    chartD J a (j p) (mfderiv I J j p ((differential hχ hp).symm (differential hχ hp v))) at hv
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hv

include h in
theorem normalCoord_deriv (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (ha : j p ∈ (extChartAt J a).source) (v : TangentSpace I p) :
    fderiv ℝ (normalCoord J T χ a) (χ p) (differential hχ hp v) =
      mfderiv I 𝓘(ℝ, F) (fun q => chartD J a (j q) (T q)) p v := by
  have hd := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  have hc := ((h.normal_smooth a).contMDiffAt
    (((isOpen_extChartAt_source a).preimage h.smooth.continuous).mem_nhds ha)).mdifferentiableAt
    (by simp)
  have he := mfderiv_comp_of_eq hc hd (χ.left_inv hp)
  rw [mfderiv_eq_fderiv, χ.left_inv hp] at he
  have hv := DFunLike.congr_fun he (differential hχ hp v)
  change fderiv ℝ (normalCoord J T χ a) (χ p) _ =
    mfderiv I 𝓘(ℝ, F) (fun q => chartD J a (j q) (T q)) p
      ((differential hχ hp).symm (differential hχ hp v)) at hv
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hv

end DivCurl.MaximalVacuum
end Curvature
