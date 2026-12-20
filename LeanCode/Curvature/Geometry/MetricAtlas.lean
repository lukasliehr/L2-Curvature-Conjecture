import Curvature.Geometry.Atlas
import Curvature.Geometry.ManifoldMetric

/-!
# Bilinear fields in the maximal atlas

Smoothness of all entries of a bilinear field is equivalent to smoothness of its
values as a map to the space of continuous bilinear forms. It suffices to check
in the preferred chart at each point.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Atlas

open Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {χ ξ : OpenPartialHomeomorph M E} {p : M}
    {g : BilinearField 𝓘(ℝ, E) M}

/-- The coordinate form in a maximal-atlas chart. -/
def coefficients (χ : OpenPartialHomeomorph M E) (g : BilinearField 𝓘(ℝ, E) M)
    (y : E) : Form E :=
  pullForm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ.symm y) (g (χ.symm y))

theorem coefficients_apply (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    (g : BilinearField 𝓘(ℝ, E) M) (u v : E) :
    coefficients χ g (χ p) u v =
      g p ((differential hχ hp).symm u) ((differential hχ hp).symm v) := by
  unfold coefficients
  rw [χ.left_inv hp]
  rfl

theorem coefficients_transition (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    (hξ : ξ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp' : p ∈ ξ.source)
    (g : BilinearField 𝓘(ℝ, E) M) (u v : E) :
    coefficients χ g (χ p) u v = coefficients ξ g (ξ p)
      (fderiv ℝ (ξ ∘ χ.symm) (χ p) u) (fderiv ℝ (ξ ∘ χ.symm) (χ p) v) := by
  rw [coefficients_apply hχ hp, coefficients_apply hξ hp', transition_apply hχ hp hξ hp',
    transition_apply hχ hp hξ hp', ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem smooth_entries_iff {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    {A : E → Form E} {U : Set E} :
    (∀ i j, ContDiffOn ℝ ∞ (fun y => A y (b i) (b j)) U) ↔ ContDiffOn ℝ ∞ A U := by
  constructor
  · intro h
    have H : ContDiffOn ℝ ∞ (fun y => fromEntries b (fun i j => A y (b i) (b j))) U := by
      unfold fromEntries
      apply ContDiffOn.sum
      intro i _
      apply ContDiffOn.sum
      intro j _
      exact (h i j).smul contDiffOn_const
    exact H.congr (fun _ _ => (fromEntries_eq b _).symm)
  exact fun h i j => (h.clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- Smoothness in one smooth chart at a point gives smoothness in another. -/
theorem coefficients_change (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source)
    (hξ : ξ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp' : p ∈ ξ.source)
    (h : ContDiffAt ℝ ∞ (coefficients ξ g) (ξ p)) :
    ContDiffAt ℝ ∞ (coefficients χ g) (χ p) := by
  have H := χ.isOpen_inter_preimage_symm ξ.open_source
  have hp0 : χ p ∈ χ.target ∩ χ.symm ⁻¹' ξ.source :=
    ⟨χ.map_source hp, by simpa [χ.left_inv hp] using hp'⟩
  have hφ : ContDiffAt ℝ ∞ (ξ ∘ χ.symm) (χ p) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas hξ (show χ.symm (χ p) ∈ ξ.source by rwa [χ.left_inv hp])).comp
        (χ p) (contMDiffAt_symm_of_mem_maximalAtlas hχ hp0.1))
  have hD := (transition_smooth hχ hξ).contDiffAt (H.mem_nhds hp0)
  have hg : ContDiffAt ℝ ∞ (coefficients ξ g ∘ (ξ ∘ χ.symm)) (χ p) :=
    ContDiffAt.comp _ (by rwa [Function.comp_apply, χ.left_inv hp]) hφ
  let L : Lin (Form E) (Form E) := flipOp (E := E) (F := ℝ)
  have hb := L.contDiff.contDiffAt.comp (χ p) (hg.clm_comp hD)
  have hc := L.contDiff.contDiffAt.comp (χ p) (hb.clm_comp hD)
  apply hc.congr_of_eventuallyEq
  filter_upwards [H.mem_nhds hp0] with y hy
  obtain ⟨z, hz, rfl⟩ := χ.surjOn hy.1
  have hz' : z ∈ ξ.source := by
    have h' : χ.symm (χ z) ∈ ξ.source := hy.2
    rwa [χ.left_inv hz] at h'
  ext u v
  change coefficients χ g (χ z) u v =
    coefficients ξ g (ξ (χ.symm (χ z))) (fderiv ℝ (ξ ∘ χ.symm) (χ z) u)
      (fderiv ℝ (ξ ∘ χ.symm) (χ z) v)
  rw [χ.left_inv hz]
  exact coefficients_transition hχ hz hξ hz' g u v

/-- Coordinate smoothness tested in all compatible charts. -/
def SmoothEntries {ι : Type*} (b : Basis ι ℝ E) (g : BilinearField 𝓘(ℝ, E) M) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M, ∀ i j,
    ContDiffOn ℝ ∞ (fun y => coefficients χ g y (b i) (b j)) χ.target

theorem smoothEntries_iff_preferred [IsManifold 𝓘(ℝ, E) ∞ M] {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ E) :
    SmoothEntries b g ↔ ∀ p : M,
      ContDiffAt ℝ ∞ (coefficients (chartAt E p) g) (chartAt E p p) := by
  constructor
  · intro h p
    have ht := (smooth_entries_iff b).mp (h _ (chart_mem_maximalAtlas p))
    exact ht.contDiffAt ((chartAt E p).open_target.mem_nhds
      ((chartAt E p).map_source (mem_chart_source E p)))
  intro h χ hχ
  apply (smooth_entries_iff b).mpr
  apply χ.open_target.contDiffOn_iff.mpr
  intro y hy
  obtain ⟨p, hp, rfl⟩ := χ.surjOn hy
  exact coefficients_change hχ hp (chart_mem_maximalAtlas p) (mem_chart_source E p) (h p)

end Curvature.Atlas
