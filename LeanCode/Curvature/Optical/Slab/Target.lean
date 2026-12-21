import Curvature.Optical.Slab.Charts

/-!
# Manifold targets of smooth slab maps

Changing the target chart requires the values to stay in its
source. This is obtained on a relative neighbourhood by continuity
of the old representative. No values of the original map outside
the time interval enter the transition.
-/

open Filter Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Slab

variable {E F W N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace W] [TopologicalSpace N]
    [ChartedSpace E W] [ChartedSpace F N]
    {I : Set ℝ} {χ ξ : OpenPartialHomeomorph W E} {ψ η : OpenPartialHomeomorph N F}
    {f : ℝ × W → N} {t : ℝ} {x : W}

local notation "A" => maximalAtlas 𝓘(ℝ,E) ∞ W
local notation "B" => maximalAtlas 𝓘(ℝ,F) ∞ N

def InCharts (I : Set ℝ) (f : ℝ × W → N) (χ : OpenPartialHomeomorph W E)
    (ψ : OpenPartialHomeomorph N F) (t : ℝ) (x : W) : Prop :=
  (∀ᶠ z in 𝓝[side I E] (t,χ x), coord χ f z ∈ ψ.source) ∧
    Germ I (coord χ (ψ ∘ f)) (t,χ x)

omit [ChartedSpace F N] in
theorem InCharts.source (h : InCharts I f χ ψ t x) (hχ : χ ∈ A) (hx : x ∈ χ.source)
    (hξ : ξ ∈ A) (hy : x ∈ ξ.source) : InCharts I f ξ ψ t x := by
  refine ⟨?_,change_source hχ hx hξ hy h.2⟩
  filter_upwards [(change_near hξ hχ hy hx t I).eventually h.1,
    coord_near hy hx t I f] with z hz he
  exact he ▸ hz

omit [ChartedSpace E W] in
theorem InCharts.target (h : InCharts I f χ ψ t x) (ht : t ∈ I) (hx : x ∈ χ.source)
    (hψ : ψ ∈ B) (hf : f (t,x) ∈ ψ.source)
    (hη : η ∈ B) (hy : f (t,x) ∈ η.source) : InCharts I f χ η t x := by
  have hz : (t,χ x) ∈ side I E := ⟨ht,mem_univ _⟩
  have ho := ψ.isOpen_inter_preimage_symm η.open_source
  have hp : coord χ (ψ ∘ f) (t,χ x) ∈ ψ.target ∩ ψ.symm ⁻¹' η.source := by
    simpa only [coord,Function.comp_apply,χ.left_inv hx] using overlap hf hy
  have hc := (h.2.regular hz).continuousWithinAt
  have hm : ∀ᶠ z in 𝓝[side I E] (t,χ x), coord χ f z ∈ η.source := by
    filter_upwards [h.1,hc (ho.mem_nhds hp)] with z hψ' hη'
    have hh : ψ.symm (ψ (coord χ f z)) ∈ η.source := hη'.2
    rwa [ψ.left_inv hψ'] at hh
  refine ⟨hm,(h.2.postcomp hz ho hp (transition hψ hη)).congr ?_⟩
  filter_upwards [h.1] with z hψ'
  change η (ψ.symm (ψ (coord χ f z))) = η (coord χ f z)
  rw [ψ.left_inv hψ']

/-- The extension condition in each pair of charts at each point. -/
def SmoothMap (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E W] [ChartedSpace F N]
    (I : Set ℝ) (f : ℝ × W → N) : Prop :=
  ∀ t ∈ I, ∀ x : W, ∀ χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ W, x ∈ χ.source →
    ∀ ψ ∈ maximalAtlas 𝓘(ℝ,F) ∞ N, f (t,x) ∈ ψ.source → InCharts I f χ ψ t x

theorem SmoothMap.of_charts (h : ∀ t ∈ I, ∀ x : W, ∃ χ ∈ A, x ∈ χ.source ∧
    ∃ ψ ∈ B, f (t,x) ∈ ψ.source ∧ InCharts I f χ ψ t x) : SmoothMap E F I f := by
  intro t ht x ξ hξ hx η hη hy
  obtain ⟨χ,hχ,hx',ψ,hψ,hp,he⟩ := h t ht x
  exact (he.source hχ hx' hξ hx).target ht hx hψ hp hη hy

theorem SmoothMap.charts_iff [IsManifold 𝓘(ℝ,E) ∞ W] [IsManifold 𝓘(ℝ,F) ∞ N] :
    SmoothMap E F I f ↔ ∀ t ∈ I, ∀ x : W, ∃ χ ∈ A, x ∈ χ.source ∧
      ∃ ψ ∈ B, f (t,x) ∈ ψ.source ∧ InCharts I f χ ψ t x := by
  refine ⟨fun h t ht x => ?_,SmoothMap.of_charts⟩
  exact ⟨chartAt E x,chart_mem_maximalAtlas _,mem_chart_source _ _,
    chartAt F (f (t,x)),chart_mem_maximalAtlas _,mem_chart_source _ _,
    h t ht x _ (chart_mem_maximalAtlas _) (mem_chart_source _ _)
      _ (chart_mem_maximalAtlas _) (mem_chart_source _ _)⟩

omit [ChartedSpace E W] [ChartedSpace F N] in
/-- All orders of a chart representative on any allowed side at the
point, including unrestricted ambient directions at a time face. -/
theorem InCharts.jet (h : InCharts I f χ ψ t x) (hc : I.OrdConnected) (hn : I.Nontrivial)
    (ht : t ∈ I) (j : ℕ) :
    ∃ (U : Set (ℝ × E)) (g : ℝ × E → F), IsOpen U ∧ (t,χ x) ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ EqOn g (coord χ (ψ ∘ f)) (side I E ∩ U) ∧
      iteratedFDerivWithin ℝ j (coord χ (ψ ∘ f)) (side I E) (t,χ x) =
        iteratedFDeriv ℝ j g (t,χ x) := by
  obtain ⟨U,g,ho,hx,hg,he⟩ := h.2.open_extension
  refine ⟨U,g,ho,hx,hg,he,ambient_jet hc hn ⟨ht,mem_univ _⟩
    (hg.contDiffAt (ho.mem_nhds hx)) ?_ j⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)]
    with z hz hu using he ⟨hz,hu⟩

end Curvature.Optical.Slab
