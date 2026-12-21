import Curvature.Optical.Slab.Target

/-!
# Product charts for spatial and angular parameters

In the product convention of Definition 29.18 the preferred charts
and every pair of smooth parameter charts give the same criterion.
The spatial and angular factors may have different model spaces.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Slab

variable {E F W N G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace W] [TopologicalSpace N]
    [ChartedSpace E W] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ,E) ∞ W] [IsManifold 𝓘(ℝ,F) ∞ N]
    {I : Set ℝ} {f : ℝ × W × N → G}

set_option backward.isDefEq.respectTransparency false

/-- Mathlib tags the product model by `ModelProd`. Use the same
product charts on the ordinary product of the normed models. -/
scoped instance (priority := low) productSpace : ChartedSpace (E × F) (W × N) :=
  prodChartedSpace E W F N

scoped instance (priority := low) product_manifold : IsManifold 𝓘(ℝ,E × F) ∞ (W × N) := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold (𝓘(ℝ,E).prod 𝓘(ℝ,F)) ∞ (W × N))

theorem product_chart {χ : OpenPartialHomeomorph W E} {ξ : OpenPartialHomeomorph N F}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ W) (hξ : ξ ∈ maximalAtlas 𝓘(ℝ,F) ∞ N) :
    χ.prod ξ ∈ maximalAtlas 𝓘(ℝ,E × F) ∞ (W × N) := by
  rw [modelWithCornersSelf_prod]
  exact mem_maximalAtlas_prod hχ hξ

theorem product_iff :
    SmoothParam (E × F) I f ↔
      ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ W, ∀ ξ ∈ maximalAtlas 𝓘(ℝ,F) ∞ N,
        ∀ t ∈ I, ∀ x ∈ χ.source, ∀ y ∈ ξ.source,
          Germ I (fun z : ℝ × E × F => f (z.1,χ.symm z.2.1,ξ.symm z.2.2))
            (t,χ x,ξ y) := by
  constructor
  · intro h χ hχ ξ hξ t ht x hx y hy
    exact h _ (product_chart hχ hξ) t ht (x,y) ⟨hx,hy⟩
  intro h
  apply SmoothParam.of_charts
  rintro t ht ⟨x,y⟩
  have hx := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) x
  have hy := chart_mem_maximalAtlas (I := 𝓘(ℝ,F)) (n := ∞) y
  exact ⟨_,product_chart hx hy,⟨mem_chart_source _ _,mem_chart_source _ _⟩,
    h _ hx _ hy t ht x (mem_chart_source _ _) y (mem_chart_source _ _)⟩

theorem SmoothParam.time_prod (h : SmoothParam (E × F) I f) (x : W) (y : N) :
    ContDiffOn ℝ ∞ (fun t => f (t,x,y)) I := by
  letI : IsManifold 𝓘(ℝ,E × F) ∞ (W × N) := product_manifold
  exact h.time (x,y)

theorem SmoothParam.spatial_prod (h : SmoothParam (E × F) I f) {t : ℝ} (ht : t ∈ I) :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,F)) 𝓘(ℝ,G) ∞ (fun z => f (t,z)) := by
  letI : IsManifold 𝓘(ℝ,E × F) ∞ (W × N) := product_manifold
  rw [← modelWithCornersSelf_prod]
  exact h.in_space ht

end Curvature.Optical.Slab
