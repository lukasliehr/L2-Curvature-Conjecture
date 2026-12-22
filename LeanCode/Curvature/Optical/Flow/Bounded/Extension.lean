import Curvature.Optical.Slab.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A smooth vector field extending the closed slab

For step 1 of `st:fm119-1:bounded-flow` combine the prescribed
local extensions by a smooth partition over the entire closed set.
At a slab point all active values lie in the same singleton.
No bound on the resulting field outside the slab is used.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Slab

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem glue {S : Set E} (hS : IsClosed S) (f : E → V)
    (h : ∀ x ∈ S, ∃ U g, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ EqOn g f (S ∩ U)) :
    ∃ G : E → V, ContDiff ℝ ∞ G ∧ EqOn G f S := by
  choose U g ho hx hg he using fun x : S => h x x.property
  have hc : S ⊆ ⋃ i, U i := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) hS U ho hc
  refine ⟨fun x => ∑ᶠ i, ρ i x • g i x,?_,fun x h => ?_⟩
  · exact contMDiff_iff_contDiff.mp
      (hρ.contMDiff_finsum_smul ho (fun i => (hg i).contMDiffOn))
  refine ρ.finsum_smul_mem_convex (g := g) h (fun i hi => ?_) (convex_singleton (𝕜 := ℝ) (f x))
  exact he i ⟨h,hρ i (subset_tsupport _ hi)⟩

theorem Smooth.extend {I : Set ℝ} {H : ℝ × E → V} (h : Smooth I H) (hI : IsClosed I) :
    ∃ G : ℝ × E → V, ContDiff ℝ ∞ G ∧ EqOn G H (side I E) :=
  glue (hI.prod isClosed_univ) H fun z hz => (h z hz).open_extension

end Curvature.Optical.Slab
