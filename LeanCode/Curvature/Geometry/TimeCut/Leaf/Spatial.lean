import Curvature.Geometry.TimeCut.Leaf.Domain

/-!
# Smooth cut flattening charts

The adjusted coordinates have ambient extensions in both directions
at every overlap. Under the leaf homeomorphism the spatial chart is
the original chart restricted to this neighbourhood.

See `st:finite-P1:cauchy-restriction`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut.Structure
open Temporal (Leaf)
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}
    {p : Cut t K} (C : Structure I t K)

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,X)

def spatial_flat (P : Patch I J t K p) : letI := C.charts
    Temporal.FlatChart R K (restricted t K) p := by
  letI := C.charts
  refine ⟨P.coordinates,P.domain_mem,P.domain_open,P.coordinates_continuous,
    P.coordinates_continuous_inv,P.turn ⁻¹' P.window,
    P.window_open.preimage P.turn_smooth.continuous,rfl,
    (P.coordinates_level p P.domain_mem).mp rfl,P.coordinates_level,?_,?_⟩
  · intro q hq a ha
    have hc := mem_extChartAt_source (I := I) q.val
    obtain ⟨f,U,F⟩ := C.extensions q a q.val ha hc
    obtain ⟨g,V,ho,hm,hg,he⟩ := P.flat.forward _ hq.1 _ hc
    let W := V ∩ g ⁻¹' P.window
    have hw : IsOpen W := hg.continuousOn.isOpen_inter_preimage ho P.window_open
    have h₀ : IsOpen (U ∩ f ⁻¹' W) := F.smooth.continuousOn.isOpen_inter_preimage F.isOpen hw
    refine ⟨P.turn ∘ g ∘ f,U ∩ f ⁻¹' W,h₀,⟨F.mem,?_⟩,P.turn_smooth.comp_contDiffOn
      (hg.comp (F.smooth.mono inter_subset_left) (fun _ hz => hz.2.1)),?_⟩
    · rw [mem_preimage,F.agrees q ha F.mem]
      exact ⟨hm,by rw [mem_preimage,(he _ hc hm).2]; exact hq.2⟩
    · intro z hz hU
      have hW : extChartAt I q.val z.val ∈ W := by
        rw [← F.agrees z hz hU.1]
        exact hU.2
      obtain ⟨hx,hy⟩ := he _ (F.mapsTo z hz hU.1) hW.1
      have h₁ : P.flat.e z.val ∈ P.window := by rw [← hy]; exact hW.2
      refine ⟨⟨hx,h₁⟩,?_⟩
      rw [Function.comp_apply,Function.comp_apply,F.agrees z hz hU.1,hy,P.coordinates_apply]
  · intro q hq a ha
    have hc := mem_extChartAt_source (I := I) q.val
    obtain ⟨f,U,ho,hm,hf,he⟩ := P.flat.inverse _ hq.1 _ hc
    obtain ⟨g,V,ho',hm',hg,he'⟩ := C.forward q a q.val ha hc
    let W := U ∩ f ⁻¹' V
    have hw : IsOpen W := hf.continuousOn.isOpen_inter_preimage ho ho'
    have h' : ContDiffOn ℝ ∞ (g ∘ f) W := hg.comp (hf.mono inter_subset_left) inter_subset_right
    refine ⟨(g ∘ f) ∘ P.turn,P.turn ⁻¹' W,hw.preimage P.turn_smooth.continuous,?_,
      h'.comp P.turn_smooth.contDiffOn (mapsTo_preimage _ _),?_⟩
    · rw [mem_preimage,P.coordinates_apply,P.turn_turn]
      refine ⟨hm,?_⟩
      rw [mem_preimage,(he _ (P.flat.e.map_source hq.1) hm).2,P.flat.e.left_inv hq.1]
      exact hm'
    · intro y hy hW
      obtain ⟨hz,hf'⟩ := he _ (P.imageSide_inverse hy).1 hW.1
      rw [← P.coordinates_symm hy] at hz hf'
      have h₀ : extChartAt I q.val (P.coordinates.symm y).val ∈ V := by rw [← hf']; exact hW.2
      rw [Function.comp_apply,Function.comp_apply,hf']
      exact he' _ hz h₀

variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Temporal.Space I g J t) (hK : K.carrier ⊆ J.carrier)

include h in
theorem flatten (s : K) (q : Leaf K (restricted t K) s) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    ∃ (c : Temporal.FlatChart R K (restricted t K) q.val)
      (χ : OpenPartialHomeomorph (Leaf K (restricted t K) s) X),
      χ ∈ maximalAtlas S ∞ (Leaf K (restricted t K) s) ∧
        χ.source = (Temporal.inclusion K (restricted t K) s) ⁻¹' c.e.source ∧
          ∀ z ∈ χ.source, c.e z.val = (0,χ z) := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  let e := leafHomeomorph (t := t) hK s
  obtain ⟨c,χ,hχ,hs,he⟩ := h.flatten (K.inclusion hK s) (e q)
  obtain ⟨ε,d,hε,hd,hside⟩ := side_near h hK q.val.val q.val.property c
  obtain ⟨V,hV,ho,hq⟩ := mem_nhds_iff.mp hside
  let P : Patch I J t K q.val := ⟨c,ε,d,hε,hd,V,ho,hq,fun _ hy => hV hy⟩
  let Y := Temporal.inclusion K (restricted t K) s
  let D := Y ⁻¹' P.domain
  have hD : IsOpen D := P.domain_open.preimage continuous_subtype_val
  let ψ := e.transOpenPartialHomeomorph χ
  have hm : ψ ∈ maximalAtlas S ∞ (Leaf K (restricted t K) s) := leaf_chart hK s hχ
  have hx : D ⊆ ψ.source := by
    intro z hz
    change e z ∈ χ.source
    rw [hs]
    exact hz.1
  refine ⟨C.spatial_flat P,ψ.restr D,restr_mem_maximalAtlas (contDiffGroupoid ∞ S) hm hD,?_,?_⟩
  · change ψ.source ∩ interior D = D
    rw [hD.interior_eq,inter_eq_self_of_subset_right hx]
  · intro z hz
    have h' := he (e z) (show e z ∈ χ.source from hz.1)
    change c.e z.val.val = (0,χ (e z)) at h'
    change P.turn (c.e z.val.val) = (0,χ (e z))
    rw [h']
    simp [Patch.turn]

end Curvature.TimeCut.Structure
