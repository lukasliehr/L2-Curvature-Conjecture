import Curvature.Geometry.OrientedVolume.Formula
import Curvature.Geometry.NormalWave.Weight

/-!
# Smoothness of the alternating volume in every compatible chart

For `st:fm010-3:volume-form`, the coefficient in a positive chart
is the smooth metric density. On an arbitrary chart we also need
the determinant of the transition derivative applied to the four
coordinate columns. No regularity of the choice of chart is needed.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Real Topology
noncomputable section

namespace Curvature.NormalFoliation.OrientedVolume

open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "S" => 𝓘(ℝ,E)

/-- Regard an alternating four-form as a covariant tensor field. -/
def field (ε : ∀ q : M, AlternatingMap ℝ (TangentSpace S q) ℝ (Fin 4)) :
    Tensor.Field E M 0 4 := fun q =>
  letI := tangent_finite S q
  (Tensor.covariantEquiv (TangentSpace S q) 4).symm (ε q).toMultilinearMap

section Change

variable {χ ξ : OpenPartialHomeomorph M E} {g : BilinearField 𝓘(ℝ,E) M}
    (hg : SmoothMetric 𝓘(ℝ,E) g) (o : ∀ q : M, Orientation ℝ (TangentSpace 𝓘(ℝ,E) q) (Fin 4))
    (e : Basis (Fin 4) ℝ E)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem columns_smooth (hχ : χ ∈ maximalAtlas S ∞ M) (hξ : ξ ∈ maximalAtlas S ∞ M)
    (v : Fin 4 → E) :
    ContDiffOn ℝ ∞ (fun z => e.det (fun i => fderiv ℝ (ξ ∘ χ.symm) z (v i)))
      (χ.target ∩ χ.symm ⁻¹' ξ.source) := by
  simp only [Basis.det_apply,Matrix.det_apply',Basis.toMatrix_apply]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => ?_)
  exact (e.coord (σ i)).toContinuousLinearMap.contDiff.comp_contDiffOn
    ((transition_smooth hχ hξ).clm_apply contDiffOn_const)

private theorem component (hχ : χ ∈ maximalAtlas S ∞ M) (hξ : ξ ∈ maximalAtlas S ∞ M)
    (ho : ∀ p : M, ∀ hp : p ∈ ξ.source, (coordinateBasis hξ hp e).orientation = o p)
    (B : Basis ι ℝ E) (i : Fin 0 → ι) (j : Fin 4 → ι) :
    ContDiffOn ℝ ∞ (Tensor.inChart B χ (field (fun p => Bel.volume (hg.flat p) (o p))) i j)
      (χ.target ∩ χ.symm ⁻¹' ξ.source) := by
  have hd := ((hg.chart_metric hξ).basisDensity_smooth e).comp (smooth_change hχ hξ)
    (fun _ hz => ξ.map_source hz.2)
  apply (hd.mul (columns_smooth e hχ hξ (B ∘ j))).congr
  intro z hz
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hz.1
  have hp' : p ∈ ξ.source := by
    have H : χ.symm (χ p) ∈ ξ.source := hz.2
    rwa [χ.left_inv hp] at H
  letI := tangent_finite S p
  have hm : LinearMap.BilinForm.toMatrix (coordinateBasis hξ hp' e) (hg.flat p).toLinearMap =
      Chart.gram (coefficients ξ g (ξ p)) e := by
    ext a b
    rw [LinearMap.BilinForm.toMatrix_apply,Chart.gram_apply,coefficients_apply hξ hp']
    rfl
  rw [Tensor.inChart_apply B hχ hp,Tensor.components_eq_evaluate,← Tensor.covariant_apply,
    field,LinearEquiv.apply_symm_apply]
  change Bel.volume (hg.flat p) (o p) (coordinateBasis hχ hp B ∘ j) = _
  rw [Bel.volume_eq _ (ho p hp'),Bel.volumeIn,AlternatingMap.smul_apply,smul_eq_mul,hm,
    coordinateBasis,Basis.det_map]
  simp only [Function.comp_apply,χ.left_inv hp,Chart.basisDensity]
  congr 1
  apply congrArg e.det
  funext k
  exact (transition_apply hχ hp hξ hp' (B (j k))).symm

/-- Smoothness for any metric and orientation with positive local charts,
in the sense of the maximal-atlas tensor regularity test. -/
theorem regular_of_local_positive
    (hl : ∀ p : M, ∃ (ξ : OpenPartialHomeomorph M E) (hξ : ξ ∈ maximalAtlas S ∞ M),
      p ∈ ξ.source ∧ ∀ q (hq : q ∈ ξ.source), (coordinateBasis hξ hq e).orientation = o q)
    (B : Basis ι ℝ E) :
    Tensor.RegularOn B ∞ (field (fun p => Bel.volume (hg.flat p) (o p))) univ := by
  intro χ hχ i j z hz
  obtain ⟨ξ,hξ,hp,ho⟩ := hl (χ.symm z)
  have hn := (χ.isOpen_inter_preimage_symm ξ.open_source).mem_nhds
    (show z ∈ χ.target ∩ χ.symm ⁻¹' ξ.source from ⟨hz.1,hp⟩)
  exact ((component hg o e hχ hξ ho B i j).contDiffAt hn).contDiffWithinAt

end Change

variable {I : Opens ℝ}

theorem smooth (d : Data (E := E) I M) (b : Basis (Fin 3) ℝ E) (a : PositiveAtlas E M)
    (B : Basis ι ℝ (ℝ × E)) :
    Tensor.RegularOn B ∞ (field (volume d b a)) univ := by
  refine regular_of_local_positive d.smooth (orientation b a) (timeFirst b) ?_ B
  intro q
  obtain ⟨χ,hχ,hx⟩ := a.cover q.2
  refine ⟨box q.1 χ,box_atlas q.1 (a.smooth _ hχ),?_,fun _ h => box_orientation b a _ hχ h⟩
  rw [box_source]
  exact ⟨mem_univ _,hx⟩

end Curvature.NormalFoliation.OrientedVolume
