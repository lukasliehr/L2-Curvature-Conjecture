import Curvature.Showcase.Data.Metric
import Curvature.Geometry.NormalLapse.Evolution

/-!
# Joint smoothness of the label fields of a smooth normal product

Let `P` be a normal parametrization of a temporal spacetime that is a smooth normal product. In
every chart `χ` of the maximal atlas of the labels, the lapse and the coefficients of the metric and
of the second form are smooth functions of `(s,y)` on the product of the closed time interval and
the target of `χ`, up to both ends of the interval. Near each point these functions are restrictions
of the smooth fields of a zero-shift patch, which are defined in an open set. The Cauchy property is
not used.
-/

open Set Filter Manifold IsManifold
open scoped ContDiff Topology

noncomputable section

universe u v w z

namespace Curvature.Showcase.Leaves

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    (h : Temporal.Space I g J t) (P : Temporal.Parametrization I g J t F)
    (Q : NormalLapse.Product (V := E3) I g J t F)
    {χ : OpenPartialHomeomorph S E3} (hχ : χ ∈ maximalAtlas 𝓘₃ ∞ S)

include Q hχ

/-- Near every point of the closed product, the three label fields are the fields of a patch. -/
theorem exists_patch {s : ℝ} (hs : s ∈ J.carrier) {x : S} (hx : x ∈ χ.source) :
    ∃ C : NormalLapse.Patch I g J t F χ, (s,χ x) ∈ C.W ∧
      ∀ᶠ z in 𝓝[J.carrier ×ˢ χ.target] (s,χ x),
        Curvature.lapse I g t (F (z.1,χ.symm z.2)) = C.n z ∧
        Atlas.coefficients χ (P.metric z.1) z.2 = C.h z ∧
        Atlas.coefficients χ (P.second h z.1) z.2 = NormalFoliation.k C.n C.B z := by
  obtain ⟨C,hC⟩ := Q.patch hχ hs hx
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (C.block.isOpen.mem_nhds hC)] with z hz hW
  obtain ⟨r,y⟩ := z
  obtain ⟨hr,hy⟩ := hz
  obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
  dsimp only
  rw [χ.left_inv hp]
  exact ⟨(C.lapse r hr p hp hW).symm,(C.spatial r hr p hp hW).symm,
    (C.second Q hχ hr hp hW).symm⟩

/-- The lapse, the metric and the second form are jointly smooth in every chart of the labels, up to
both ends of the time interval. -/
theorem joint_forms :
    ContDiffOn ℝ ∞ (fun z : ℝ × E3 => Curvature.lapse I g t (F (z.1,χ.symm z.2)))
      (J.carrier ×ˢ χ.target) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × E3 => Atlas.coefficients χ (P.metric z.1) z.2)
      (J.carrier ×ˢ χ.target) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × E3 => Atlas.coefficients χ (P.second h z.1) z.2)
      (J.carrier ×ˢ χ.target) := by
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨s,y⟩ ⟨hs,hy⟩ <;>
    obtain ⟨x,hx,rfl⟩ := χ.surjOn hy <;>
    obtain ⟨C,hC,he⟩ := exists_patch h P Q hχ hs hx
  · exact (C.block.lapse.contDiffAt (C.block.isOpen.mem_nhds hC)).contDiffWithinAt
      |>.congr_of_eventuallyEq_of_mem (he.mono fun _ h => h.1) ⟨hs,χ.map_source hx⟩
  · exact (C.block.spatial.contDiffAt (C.block.isOpen.mem_nhds hC)).contDiffWithinAt
      |>.congr_of_eventuallyEq_of_mem (he.mono fun _ h => h.2.1) ⟨hs,χ.map_source hx⟩
  · exact (C.block.k_smooth.contDiffAt (C.block.isOpen.mem_nhds hC)).contDiffWithinAt
      |>.congr_of_eventuallyEq_of_mem (he.mono fun _ h => h.2.2) ⟨hs,χ.map_source hx⟩

end Curvature.Showcase.Leaves
