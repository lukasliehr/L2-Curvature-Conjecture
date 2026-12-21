import Curvature.Einstein.Cap.Collar.Restriction
import Curvature.Einstein.Cap.Gluing.Restrict

/-!
# Transporting a collar by a matching isometry

For `st:einstein-b:cap-matching:same-side`, composition in both
directions retains open representatives through the boundary. The
restricted isometry has precisely the two product images as its
domain and codomain.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε b : ℝ}
    {A : Face N M ε} {B : Face N P ε} {V : Set N} {F : ℝ × N → M}

namespace LocalMatch

variable {e : OpenPartialHomeomorph M P}

theorem transport (h : LocalMatch A B e) (hF : Collar A b V F)
    (hs : F '' box ε b V ⊆ e.source) : Collar B b V (e ∘ F) := by
  have hm : MapsTo F (box ε b V) e.source := fun _ hz => hs (mem_image_of_mem _ hz)
  have he : Topology.IsOpenEmbedding ((box ε b V).restrict (e ∘ F)) := by
    refine .of_continuous_injective_isOpenMap
      (e.continuousOn.comp_continuous hF.embedding.continuous (fun z => hm z.property))
      (injOn_iff_injective.mp (e.injOn.comp (injOn_iff_injective.mpr hF.embedding.injective) hm)) ?_
    intro U hu
    change IsOpen ((e ∘ (box ε b V).restrict F) '' U)
    rw [Set.image_comp]
    apply e.isOpen_image_of_subset_source (hF.embedding.isOpenMap _ hu)
    rintro _ ⟨z,_,rfl⟩
    exact hm z.property
  refine ⟨hF.positive,hF.openBase,he,?_,?_,?_,?_⟩
  · intro q hq
    rw [Function.comp_apply,hF.labels q hq]
    exact h.labels q (hF.image_contains (Subset.refl V) (mem_image_of_mem _ hq) |> hs)
  · intro s ht q hq
    exact (h.boundary _ (hm (show (s,q) ∈ box ε b V from ⟨ht,hq⟩))).symm.trans
      (hF.boundary s ht q hq)
  · intro χ hχ s ht q hq hq' a ha
    let p := F (s,q)
    have hp : p ∈ e.source := hm (show (s,q) ∈ box ε b V from ⟨ht,hq⟩)
    have hc := mem_extChartAt_source (I := R) p
    obtain ⟨f,U,hu,hx,hf,hf'⟩ := hF.forward χ hχ s ht q hq hq' p hc
    obtain ⟨g,W,hg⟩ := h.isometry.extensions p hp p a hc ha
    refine ⟨g ∘ f,U ∩ f ⁻¹' W,hf.continuousOn.isOpen_inter_preimage hu hg.isOpen,
      ⟨hx,?_⟩,hg.smooth.comp (hf.mono inter_subset_left) inter_subset_right,?_⟩
    · change f (s,χ q) ∈ W
      rw [(hf' s ht q hq hq' hx).2]
      exact hg.mem
    · rintro r hr y hy hy' ⟨hz,hw⟩
      obtain ⟨hc',hf''⟩ := hf' r hr y hy hy' hz
      have hw' : extChartAt R p (F (r,y)) ∈ W := hf'' ▸ (show f (r,χ y) ∈ W from hw)
      exact ⟨hg.mapsTo _ hc' hw',by rw [Function.comp_apply,hf'']; exact hg.agrees _ hc' hw'⟩
  · intro χ hχ s ht q hq hq' a ha
    let p := F (s,q)
    have hp : p ∈ e.source := hm (show (s,q) ∈ box ε b V from ⟨ht,hq⟩)
    have hc := mem_extChartAt_source (I := R) p
    obtain ⟨f,U,hu,hx,hf,hf'⟩ := hF.inverse χ hχ s ht q hq hq' p hc
    obtain ⟨g,W,hg⟩ := h.inverse.extensions (e p) (e.map_source hp) a p ha
      (by rwa [e.left_inv hp])
    refine ⟨f ∘ g,W ∩ g ⁻¹' U,hg.smooth.continuousOn.isOpen_inter_preimage hg.isOpen hu,
      ⟨hg.mem,?_⟩,hf.comp (hg.smooth.mono inter_subset_left) inter_subset_right,?_⟩
    · change g (extChartAt R a (e p)) ∈ U
      rw [hg.agrees (e p) ha hg.mem,e.left_inv hp]
      exact hx
    · rintro r hr y hy hy' ⟨hw,hz⟩
      have hp' : F (r,y) ∈ e.source := hm (show (r,y) ∈ box ε b V from ⟨hr,hy⟩)
      have hc' := hg.mapsTo _ hy' hw
      have hg' := hg.agrees _ hy' hw
      simp only [Function.comp_apply,e.left_inv hp'] at hc' hg' hz ⊢
      rw [hg']
      exact hf' r hr y hy hc' (hg' ▸ (show g (extChartAt R a (e (F (r,y)))) ∈ U from hz))

theorem collar (h : LocalMatch A B e) (hF : Collar A b univ F)
    {K : Set N} (hK : IsCompact K) (hs : A.j '' K ⊆ e.source) :
    ∃ (b' : ℝ) (V : Set N) (d : OpenPartialHomeomorph M P), 0 < b' ∧ b' ≤ b ∧ IsOpen V ∧ K ⊆ V ∧
      LocalMatch A B d ∧ Collar A b' V F ∧ Collar B b' V (d ∘ F) ∧
      d.source = F '' box ε b' V ∧ d.target = (d ∘ F) '' box ε b' V ∧
      A.j '' K ⊆ d.source ∧ B.j '' K ⊆ d.target ∧
      d.source ∩ (R).boundary M = A.j '' V ∧ d.target ∩ (R).boundary P = B.j '' V ∧
      d.source ⊆ e.source ∧ EqOn d e d.source := by
  obtain ⟨b',V,hb,hle,ho,hv,hR,hi⟩ := hF.shrink hK e.open_source hs
  let d := e.restr (F '' box ε b' V)
  have hd : LocalMatch A B d := h.restrict _
  have he : d.source = F '' box ε b' V := by
    unfold d
    rw [OpenPartialHomeomorph.restr_source,hR.image_open.interior_eq,
      inter_eq_right.mpr hi]
  have ht : d.target = (d ∘ F) '' box ε b' V := by
    rw [← d.image_source_eq_target,he,Set.image_comp]
  have hD := hd.transport hR he.ge
  refine ⟨b',V,d,hb,hle,ho,hv,hd,hR,hD,he,ht,?_,?_,?_,?_,fun _ hp => hp.1,fun _ _ => rfl⟩
  · rw [he]; exact hR.image_contains hv
  · rw [ht]; exact hD.image_contains hv
  · rw [he]; exact hR.boundary_image
  · rw [ht]; exact hD.boundary_image

end LocalMatch
end Curvature.Einstein.Cap
