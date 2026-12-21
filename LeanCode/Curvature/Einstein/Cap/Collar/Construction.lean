import Curvature.Einstein.Cap.Collar.Labels

/-!
# A collar round either included end of a smooth clock product

For `st:einstein-b:cap-matching:same-side`, translate the time by the
included end and use the inverse product label of the prescribed cap.
All chart calculations apply on the actual one-sided interval, and
the representatives are smooth on open sets in the full model spaces.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {N M Q : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace Q] [ChartedSpace Space Q] {ε : ℝ} {A : Face N M ε}
    {J : Time.Domain} {t : M → ℝ} {Y : ℝ × Q → M} {c : J}

namespace ClockProduct

variable [IsManifold S ∞ N] [IsManifold S ∞ Q] (P : ClockProduct J t Y)

theorem collar (hc : ∀ q, t (A.j q) = c.val) (hi : Inward J c ε) :
    ∃ b : ℝ, Collar A b univ (P.collarMap A c) := by
  obtain ⟨b,hb,ht,he⟩ := hi.width
  have ho : Topology.IsOpenEmbedding
      ((box ε b (univ : Set N)).restrict (P.collarMap A c)) := by
    have hu := (P.patch_open hc).comp (Homeomorph.Set.univ N).isOpenEmbedding
    exact P.homeo.isOpenEmbedding.comp (((hi.translation ht).prodMap hu).comp
      (Homeomorph.Set.prod (window ε b) (univ : Set N)).isOpenEmbedding)
  refine ⟨b,hb,isOpen_univ,ho,?_,?_,?_,?_⟩
  · intro q _
    simp only [collarMap,add_zero,P.patch_left hc]
  · intro s hs q _
    rw [P.boundary,collarMap,P.level _ (ht hs),he s hs]
  · intro χ hχ s hs q _ hq a ha
    let ξ := chartAt Space (P.patch A q)
    have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (P.patch A q)
    have hx : P.patch A q ∈ ξ.source := mem_chart_source _ _
    obtain ⟨f,U,hu,hx',hf,hf'⟩ := P.forward_label hχ hξ hq hx
    obtain ⟨D,hd⟩ := P.chart ξ hξ _ (ht hs) _ hx a ha
    let L := fun z : ℝ × Space => (c.val+z.1,f z.2)
    have hL : ContDiffOn ℝ ∞ L (Prod.snd ⁻¹' U) :=
      (contDiffOn_const.add contDiffOn_fst).prodMk (hf.comp contDiffOn_snd (mapsTo_preimage _ _))
    refine ⟨D.f ∘ L,(Prod.snd ⁻¹' U) ∩ L ⁻¹' D.D,
      hL.continuousOn.isOpen_inter_preimage (hu.preimage continuous_snd) D.isOpen,⟨hx',?_⟩,
      D.smooth.comp (hL.mono inter_subset_left) inter_subset_right,?_⟩
    · change (c.val+s,f (χ q)) ∈ D.D
      rw [(hf' q hq hx').2]
      exact hd
    · rintro r hr y _ hy ⟨hy',hz⟩
      obtain ⟨hξ',hfy⟩ := hf' y hy hy'
      change (c.val+r,f (χ y)) ∈ D.D at hz
      rw [hfy] at hz
      refine ⟨D.maps _ (ht hr) _ hξ' hz,?_⟩
      change D.f (c.val+r,f (χ y)) = _
      rw [hfy]
      exact D.agrees _ (ht hr) _ hξ' hz
  · intro χ hχ s hs q _ hq a ha
    let ξ := chartAt Space (P.patch A q)
    have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (P.patch A q)
    have hx : P.patch A q ∈ ξ.source := mem_chart_source _ _
    obtain ⟨g,U,hu,hx',hg,hg'⟩ := P.inverse_label hc hχ hξ hq hx
    have hm : P.label (P.collarMap A c (s,q)) ∈ ξ.source := by
      rw [collarMap,P.label_map (ht hs)]
      exact hx
    obtain ⟨f,W,hw,hm',hf,hf'⟩ := P.inverse ξ hξ _ hm a ha
    have hz (r : ℝ) (hr : r ∈ window ε b) (y : N)
        (hy : P.collarMap A c (r,y) ∈ (extChartAt R a).source)
        (hy' : extChartAt R a (P.collarMap A c (r,y)) ∈ W) :
        P.patch A y ∈ ξ.source ∧ f (extChartAt R a (P.collarMap A c (r,y))) =
          (c.val+r,ξ (P.patch A y)) := by
      have hh : P.label (P.collarMap A c (r,y)) ∈ ξ.source ∧
          f (extChartAt R a (P.collarMap A c (r,y))) =
            (t (P.collarMap A c (r,y)),ξ (P.label (P.collarMap A c (r,y)))) := hf' _ hy hy'
      simp only [collarMap,P.level _ (ht hr),P.label_map (ht hr)] at hh ⊢
      exact hh
    let L := fun z : ℝ × Space => (z.1-c.val,g z.2)
    have hL : ContDiffOn ℝ ∞ L (Prod.snd ⁻¹' U) :=
      (contDiffOn_fst.sub contDiffOn_const).prodMk (hg.comp contDiffOn_snd (mapsTo_preimage _ _))
    refine ⟨L ∘ f,W ∩ f ⁻¹' (Prod.snd ⁻¹' U),
      hf.continuousOn.isOpen_inter_preimage hw (hu.preimage continuous_snd),⟨hm',?_⟩,
      hL.comp (hf.mono inter_subset_left) inter_subset_right,?_⟩
    · change (f (extChartAt R a (P.collarMap A c (s,q)))).2 ∈ U
      rw [(hz s hs q ha hm').2]
      exact hx'
    · rintro r hr y _ hy ⟨hy',hw'⟩
      obtain ⟨hξ',hfy⟩ := hz r hr y hy hy'
      change (f (extChartAt R a (P.collarMap A c (r,y)))).2 ∈ U at hw'
      rw [hfy] at hw'
      obtain ⟨hy'',hgy⟩ := hg' y hξ' hw'
      exact ⟨hy'',by simp only [Function.comp_apply,hfy,L,add_sub_cancel_left,ξ,hgy]⟩

end ClockProduct
end Curvature.Einstein.Cap
