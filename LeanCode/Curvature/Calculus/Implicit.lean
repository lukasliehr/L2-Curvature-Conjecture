import Curvature.Hilbert.ImplicitGraph

/-!
# An implicit graph inside an arbitrary open set

Lemma 28.5 (`st:xb-030:implicit`). At finite order use the actual
neighbourhood of regularity of the local implicit map. At infinite
order restrict the equation to a product first, so that the smooth
graph lemma can reapply the implicit function theorem at every point.
The derivative identity is independent of the extension of the graph.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Calculus

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {O : Set (P × E)} {f : P × E → F} {z : P} {u : E} {n : ℕ∞ω}

private theorem graph_near (ho : IsOpen O) (hf : ContDiffOn ℝ n f O) (hn : n ≠ 0)
    (hp : (z,u) ∈ O) (hz : f (z,u) = 0)
    (hi : ((fderiv ℝ f (z,u)).comp (ContinuousLinearMap.inr ℝ P E)).IsInvertible) :
    ∃ (U : Set P) (V : Set E) (g : P → E),
      IsOpen U ∧ z ∈ U ∧ IsOpen V ∧ u ∈ V ∧ U ×ˢ V ⊆ O ∧
      MapsTo g U V ∧ ContDiffOn ℝ n g U ∧ g z = u ∧
      ∀ a ∈ U, ∀ b ∈ V, f (a,b) = 0 ↔ b = g a := by
  have hm := ho.mem_nhds hp
  by_cases hn' : n = ∞
  · subst n
    obtain ⟨A,B,hA,hzA,hB,huB,hs⟩ := mem_nhds_prod_iff'.mp hm
    obtain ⟨U,V,g,hU,hzU,hUA,hV,huV,hVB,hg,hc,he,h⟩ :=
      Hilbert.implicit_graph hA hB (hf.mono hs) hzA huB hz hi
    exact ⟨U,V,g,hU,hzU,hV,huV,(prod_mono hUA hVB).trans hs,hg,hc,he,h⟩
  let h := hf.contDiffAt hm
  let g := h.implicitFunction hn hi
  have he : g z = u := h.implicitFunction_apply_self hn hi
  have hc : ContDiffAt ℝ n g z := h.contDiffAt_implicitFunction hn hi
  have h₀ : ∀ᶠ p in 𝓝 (z,u), p ∈ O ∧ (f p = 0 ↔ p.2 = g p.1) := by
    filter_upwards [hm,h.eventually_apply_eq_iff_implicitFunction hn hi] with p hp hp'
    exact ⟨hp,by rw [← hz,hp']; exact eq_comm⟩
  obtain ⟨A,V,hA,hzA,hV,huV,hAV⟩ := mem_nhds_prod_iff'.mp h₀
  have hg : g ⁻¹' V ∈ 𝓝 z := hc.continuousAt (hV.mem_nhds (he.symm ▸ huV))
  obtain ⟨U,hsub,hU,hzU⟩ :=
    mem_nhds_iff.mp (inter_mem (hA.mem_nhds hzA) (inter_mem hg (hc.eventually hn')))
  have hUV := (prod_mono (show U ⊆ A from fun _ ha => (hsub ha).1) (Subset.refl V)).trans hAV
  exact ⟨U,V,g,hU,hzU,hV,huV,fun _ hp => (hUV hp).1,fun _ ha => (hsub ha).2.1,
    fun _ ha => (hsub ha).2.2.contDiffWithinAt,he,
    fun a ha b hb => (hUV (show (a,b) ∈ U ×ˢ V from ⟨ha,hb⟩)).2⟩

theorem implicit_graph (ho : IsOpen O) (hf : ContDiffOn ℝ n f O) (hn : n ≠ 0)
    (hp : (z,u) ∈ O) (hz : f (z,u) = 0)
    (hi : ((fderiv ℝ f (z,u)).comp (ContinuousLinearMap.inr ℝ P E)).IsInvertible) :
    ∃ (U : Set P) (V : Set E) (g : P → E),
      IsOpen U ∧ z ∈ U ∧ IsOpen V ∧ u ∈ V ∧ U ×ˢ V ⊆ O ∧
      MapsTo g U V ∧ ContDiffOn ℝ n g U ∧ g z = u ∧
      (∀ a ∈ U, ∀ b ∈ V, f (a,b) = 0 ↔ b = g a) ∧
      ((fderiv ℝ f (z,u)).comp (ContinuousLinearMap.inr ℝ P E)).comp (fderiv ℝ g z) =
        -(fderiv ℝ f (z,u)).comp (ContinuousLinearMap.inl ℝ P E) := by
  obtain ⟨U,V,g,hU,hzU,hV,huV,hUV,hg,hc,he,h⟩ := graph_near ho hf hn hp hz hi
  refine ⟨U,V,g,hU,hzU,hV,huV,hUV,hg,hc,he,h,?_⟩
  have h₀ := hf.contDiffAt (ho.mem_nhds hp)
  have ht : Tendsto (fun a => (a,g a)) (𝓝 z) (𝓝 (z,u)) := by
    rw [← he]
    exact continuousAt_id.prodMk_nhds (hc.continuousOn.continuousAt (hU.mem_nhds hzU))
  have h₁ : g =ᶠ[𝓝 z] h₀.implicitFunction hn hi := by
    filter_upwards [hU.mem_nhds hzU,ht.eventually
      (h₀.eventually_apply_eq_iff_implicitFunction hn hi)] with a ha ha'
    exact (ha'.mp (((h a ha _ (hg ha)).mpr rfl).trans hz.symm)).symm
  have hd := ((h₀.hasStrictFDerivAt_implicitFunction hn hi).hasFDerivAt.congr_of_eventuallyEq h₁).fderiv
  rw [hd]
  ext v
  simp only [ContinuousLinearMap.comp_apply,neg_apply,map_neg,
    hi.self_apply_inverse]

end Curvature.Calculus
