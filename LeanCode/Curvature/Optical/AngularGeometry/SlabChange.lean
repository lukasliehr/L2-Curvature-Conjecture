import Curvature.Optical.AngularGeometry.Change
import Curvature.Optical.AngularGeometry.SlabGradient

/-!
# Fields on a normal product do not depend on the chart

For `st:fm114-1:geometry`. The transition between two product charts keeps the time and is a
change of coordinates of the metric. Hence the differential, the covariant derivative of a vector
field and the covariant derivative of a tensor, defined in the preferred chart at each point, have
the coordinate expression of `LocalMetric` in every product chart.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Atlas (coefficients differential coefficients_apply)
open Chart (Form Lin slotAction)
open ClosedData (coords productForm_apply)
open Slab (side coord change)

variable {J : Time.Domain} {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    {χ ξ : OpenPartialHomeomorph M E} {p : ℝ × M}

local notation "𝓢" => 𝓘(ℝ,E)

/-- The preferred chart at a point. -/
def preferred (p : ℝ × M) : OpenPartialHomeomorph M E := chartAt E p.2

omit [NormedSpace ℝ E] in
theorem preferred_source (p : ℝ × M) : p.2 ∈ (preferred p : OpenPartialHomeomorph M E).source :=
  mem_chart_source E p.2

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem preferred_atlas (p : ℝ × M) : preferred p ∈ maximalAtlas 𝓢 ∞ M :=
  chart_mem_maximalAtlas p.2

/-- The tangent space is the model space read in the preferred chart. -/
theorem frame_preferred (p : ℝ × M) (X : ℝ × E) : frame (preferred p) p X = X := by
  have h : (mfderiv 𝓢 𝓢 (chartAt E p.2) p.2 : E →L[ℝ] E) = tangentCoordChange 𝓢 p.2 p.2 p.2 :=
    mfderiv_chartAt_eq_tangentCoordChange (I := 𝓢) (mem_chart_source E p.2)
  have hv : tangentCoordChange 𝓢 p.2 p.2 p.2 X.2 = X.2 := tangentCoordChange_self (by simp)
  exact Prod.ext rfl ((congrArg (fun B : E →L[ℝ] E => B X.2) h).trans hv)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem frame_injective (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source) :
    (frame χ p).IsInvertible :=
  ⟨(ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (differential hχ hx),rfl⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The differential of a transition, within the slab. -/
theorem transition_frame (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (hy : p.2 ∈ ξ.source) (X : ℝ × E) :
    fderivWithin ℝ (change χ ξ) (side J.carrier E) (coords χ p) (frame χ p X) = frame ξ p X := by
  have hz : χ p.2 ∈ χ.target ∩ χ.symm ⁻¹' ξ.source := Slab.overlap hx hy
  have hd : HasFDerivAt (ξ ∘ χ.symm) (fderiv ℝ (ξ ∘ χ.symm) (χ p.2)) (coords χ p).2 :=
    (((Slab.transition hχ hξ).contDiffAt ((χ.isOpen_inter_preimage_symm ξ.open_source).mem_nhds
      hz)).differentiableAt (by simp)).hasFDerivAt
  have h : HasFDerivAt (change χ ξ) ((ContinuousLinearMap.fst ℝ ℝ E).prod
      ((fderiv ℝ (ξ ∘ χ.symm) (χ p.2)).comp (.snd ℝ ℝ E))) (coords χ p) :=
    hasFDerivAt_fst.prodMk (hd.comp (coords χ p) hasFDerivAt_snd)
  rw [h.hasFDerivWithinAt.fderivWithin (side_unique J E _ ⟨hp,mem_univ _⟩),
    frame_apply hχ hx,frame_apply hξ hy]
  refine Prod.ext rfl ?_
  change fderiv ℝ (ξ ∘ χ.symm) (χ p.2) (differential hχ hx X.2) = _
  rw [Atlas.transition_apply hχ hx hξ hy]
  exact congrArg (differential hξ hy) ((differential hχ hx).symm_apply_apply X.2)

variable [FiniteDimensional ℝ E] (D : NormalSlab J E M)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The metric in a chart is the metric of the tangent space. -/
theorem metricIn_frame (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hx : p.2 ∈ χ.source) (X Y : ℝ × E) :
    D.metricIn χ (coords χ p) (frame χ p X) (frame χ p Y) = D.metric p X Y := by
  rw [metricIn_apply,metric_apply,D.lapseIn_coords hx,frame_apply hχ hx,frame_apply hχ hx]
  exact congrArg (_ + ·) (D.spatialIn_coords hχ hx X.2 Y.2)

section Transition

variable {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {Ξ : Set Θ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Two product charts of the slab are related by a change of coordinates. -/
theorem transition (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M)
    (hΞ : IsOpen Ξ) : Change (D.chart hχ hΞ) (D.chart hξ hΞ) (change χ ξ)
      (univ ×ˢ (χ.target ∩ χ.symm ⁻¹' ξ.source)) where
  isOpen := isOpen_univ.prod (χ.isOpen_inter_preimage_symm ξ.open_source)
  sub := prod_mono Subset.rfl inter_subset_left
  smooth := (Slab.change_smooth hχ hξ).mono inter_subset_right
  slab := Slab.change_maps J.carrier χ ξ
  maps := fun z hz => ⟨⟨hz.1.1,mem_univ _⟩,mem_univ _,ξ.map_source hz.2.2.2⟩
  angles := rfl
  invertible := by
    intro z hz
    let p : ℝ × M := (z.1,χ.symm z.2)
    have hc : coords χ p = z := Prod.ext rfl (χ.right_inv hz.2.2.1)
    obtain ⟨e,he⟩ := frame_injective (p := p) hχ (χ.map_target hz.2.2.1)
    obtain ⟨e',he'⟩ := frame_injective (p := p) hξ hz.2.2.2
    refine ⟨e.symm.trans e',ContinuousLinearMap.ext fun X => ?_⟩
    have h := transition_frame (p := p) hχ hξ hz.1.1 (χ.map_target hz.2.2.1) hz.2.2.2 (e.symm X)
    rw [hc,← he,← he'] at h
    have hX : (e : Lin (ℝ × E) (ℝ × E)) (e.symm X) = X := e.apply_symm_apply X
    rw [hX] at h
    exact h.symm
  metric := by
    intro z hz X Y
    let p : ℝ × M := (z.1,χ.symm z.2)
    have hs : p.2 ∈ χ.source := χ.map_target hz.2.2.1
    have hy : p.2 ∈ ξ.source := hz.2.2.2
    have hc : coords χ p = z := Prod.ext rfl (χ.right_inv hz.2.2.1)
    have hc' : change χ ξ z = coords ξ p := rfl
    obtain ⟨e,he⟩ := frame_injective (p := p) hχ hs
    have hX (X : ℝ × E) : frame χ p (e.symm X) = X := by
      rw [← he]
      exact e.apply_symm_apply X
    have ht (X : ℝ × E) : fderivWithin ℝ (change χ ξ) (side J.carrier E) z X =
        frame ξ p (e.symm X) := by
      have h := transition_frame (p := p) hχ hξ hz.1.1 hs hz.2.2.2 (e.symm X)
      rwa [hc,hX] at h
    change D.metricIn χ z X Y = D.metricIn ξ (change χ ξ z)
      (fderivWithin ℝ (change χ ξ) (side J.carrier E) z X)
      (fderivWithin ℝ (change χ ξ) (side J.carrier E) z Y)
    rw [ht,ht,hc',D.metricIn_frame hξ hy,← D.metricIn_frame hχ hs,hc,hX,hX]

end Transition

end Curvature.Optical.AngularGeometry.NormalSlab
