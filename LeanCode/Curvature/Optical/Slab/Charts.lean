import Curvature.Optical.Slab.Basic
import Curvature.Geometry.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Changing the parameter chart on a time slab

For Definition 29.18, pull back the full open extension by the
ordinary chart transition with the time coordinate fixed. On the
allowed side the old and new representatives agree as germs.
-/

open Filter Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Slab

variable {E F W N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace W] [ChartedSpace E W]
    {I : Set ℝ} {χ ξ : OpenPartialHomeomorph W E} {t : ℝ} {x : W}

local notation "A" => maximalAtlas 𝓘(ℝ,E) ∞ W

def coord (χ : OpenPartialHomeomorph W E) (f : ℝ × W → N) (z : ℝ × E) := f (z.1,χ.symm z.2)

def change (ξ χ : OpenPartialHomeomorph W E) (z : ℝ × E) : ℝ × E :=
  (z.1,χ (ξ.symm z.2))

omit [NormedSpace ℝ E] [ChartedSpace E W] in
theorem change_at (hx : x ∈ ξ.source) (t : ℝ) (χ : OpenPartialHomeomorph W E) :
    change ξ χ (t,ξ x) = (t,χ x) := by simp [change,ξ.left_inv hx]

omit [NormedSpace ℝ E] [ChartedSpace E W] in
theorem change_maps (I : Set ℝ) (ξ χ : OpenPartialHomeomorph W E) :
    MapsTo (change ξ χ) (side I E) (side I E) := fun _ hz => ⟨hz.1,mem_univ _⟩

theorem transition (hξ : ξ ∈ A) (hχ : χ ∈ A) :
    ContDiffOn ℝ ∞ (χ ∘ ξ.symm) (ξ.target ∩ ξ.symm ⁻¹' χ.source) := by
  apply (ξ.isOpen_inter_preimage_symm χ.open_source).contDiffOn_iff.mpr
  intro z hz
  exact contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas hχ hz.2).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas hξ hz.1))

omit [NormedSpace ℝ E] [ChartedSpace E W] in
theorem overlap (hx : x ∈ ξ.source) (hy : x ∈ χ.source) :
    ξ x ∈ ξ.target ∩ ξ.symm ⁻¹' χ.source :=
  ⟨ξ.map_source hx,show ξ.symm (ξ x) ∈ χ.source by rwa [ξ.left_inv hx]⟩

theorem change_smooth (hξ : ξ ∈ A) (hχ : χ ∈ A) :
    ContDiffOn ℝ ∞ (change ξ χ) (univ ×ˢ (ξ.target ∩ ξ.symm ⁻¹' χ.source)) :=
  contDiffOn_fst.prodMk ((transition hξ hχ).comp contDiffOn_snd fun _ hz => hz.2)

theorem change_near (hξ : ξ ∈ A) (hχ : χ ∈ A)
    (hx : x ∈ ξ.source) (hy : x ∈ χ.source) (t : ℝ) (I : Set ℝ) :
    Tendsto (change ξ χ) (𝓝[side I E] (t,ξ x)) (𝓝[side I E] (t,χ x)) := by
  have hn := (isOpen_univ.prod (ξ.isOpen_inter_preimage_symm χ.open_source)).mem_nhds
    (show (t,ξ x) ∈ univ ×ˢ (ξ.target ∩ ξ.symm ⁻¹' χ.source) from ⟨mem_univ _,overlap hx hy⟩)
  have hc := (change_smooth hξ hχ).continuousOn.continuousAt hn
  simpa only [change_at hx] using hc.continuousWithinAt.tendsto_nhdsWithin (change_maps I ξ χ)

omit [NormedSpace ℝ E] [ChartedSpace E W] in
theorem coord_near (hx : x ∈ ξ.source) (hy : x ∈ χ.source) (t : ℝ) (I : Set ℝ)
    (f : ℝ × W → N) :
    coord χ f ∘ change ξ χ =ᶠ[𝓝[side I E] (t,ξ x)] coord ξ f := by
  have ho := ξ.isOpen_inter_preimage_symm χ.open_source
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt (ho.mem_nhds (overlap hx hy)))] with z hz
  change f (z.1,χ.symm (χ (ξ.symm z.2))) = f (z.1,ξ.symm z.2)
  rw [χ.left_inv hz.2]

theorem change_source {f : ℝ × W → F} (hχ : χ ∈ A) (hy : x ∈ χ.source)
    (hξ : ξ ∈ A) (hx : x ∈ ξ.source) (h : Germ I (coord χ f) (t,χ x)) :
    Germ I (coord ξ f) (t,ξ x) := by
  have h' : Germ I (coord χ f) (change ξ χ (t,ξ x)) := by rwa [change_at hx]
  exact (h'.precomp (isOpen_univ.prod (ξ.isOpen_inter_preimage_symm χ.open_source))
    ⟨mem_univ _,overlap hx hy⟩ (change_smooth hξ hχ) (change_maps I ξ χ)).congr
      (coord_near hx hy t I f)

/-- A Euclidean-valued map with manifold parameters. -/
def SmoothParam (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E W] (I : Set ℝ) (f : ℝ × W → F) : Prop :=
  ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ W, ∀ t ∈ I, ∀ x ∈ χ.source, Germ I (coord χ f) (t,χ x)

namespace SmoothParam

variable {f : ℝ × W → F}

theorem of_charts (h : ∀ t ∈ I, ∀ x : W, ∃ χ ∈ A, x ∈ χ.source ∧
    Germ I (coord χ f) (t,χ x)) : SmoothParam E I f := by
  intro ξ hξ t ht x hx
  obtain ⟨χ,hχ,hy,he⟩ := h t ht x
  exact change_source hχ hy hξ hx he

theorem chart (h : SmoothParam E I f) (hχ : χ ∈ A) :
    ContDiffOn ℝ ∞ (coord χ f) (I ×ˢ χ.target) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  have hg := h χ hχ t ht _ (χ.map_target hz)
  rw [χ.right_inv hz] at hg
  exact (hg.regular ⟨ht,mem_univ _⟩).mono (prod_mono Subset.rfl (subset_univ _))

variable [IsManifold 𝓘(ℝ,E) ∞ W] (h : SmoothParam E I f)
include h

theorem time (x : W) : ContDiffOn ℝ ∞ (fun t => f (t,x)) I := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source _ _
  have he : e ∈ A := chart_mem_maximalAtlas x
  refine ((h.chart he).comp (contDiffOn_id.prodMk (contDiffOn_const (c := e x)))
    (fun _ ht => ⟨ht,e.map_source hx⟩)).congr ?_
  intro t _
  simp [coord,e.left_inv hx]

theorem derivative (ht : t ∈ I) (x : W) :
    HasDerivWithinAt (fun s => f (s,x)) (derivWithin (fun s => f (s,x)) I t) I t :=
  ((h.time x).differentiableOn (by simp) _ ht).hasDerivWithinAt

theorem in_space (ht : t ∈ I) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (fun x => f (t,x)) := by
  intro x
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source _ _
  have he : e ∈ A := chart_mem_maximalAtlas x
  have hd : ContDiffOn ℝ ∞ (fun y => coord e f (t,y)) e.target :=
    (h.chart he).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht,hy⟩
  have hc := (hd.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).contMDiffAt
  refine (hc.comp x (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp [coord,e.left_inv hy]

end SmoothParam
end Curvature.Optical.Slab
