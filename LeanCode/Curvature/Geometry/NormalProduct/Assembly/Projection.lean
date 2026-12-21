import Curvature.Geometry.Temporal.Basic

/-!
# Smooth spatial readout of an ambient trajectory

For `st:main:normal-product`, evaluate into a full level. If its
ambient inclusion has smooth open representatives then so does
every smooth spatial readout, even from a boundary point. The proof
uses the spatial projection of a flattening chart on that level.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Space
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} [FiniteDimensional ℝ E]
    [∀ s : J, ChartedSpace X (Leaf J t s)] (h : Space I g J t)

local notation "S" => 𝓘(ℝ,X)
include h

theorem leaf_readout {s : J} {Y : M → Leaf J t s}
    (hY : HasChartExtensions I I (Temporal.inclusion J t s ∘ Y))
    {O : Set (Leaf J t s)} (hO : IsOpen O) {L : Leaf J t s → X}
    (hL : ContMDiffOn S S ∞ L O)
    {p a : M} (ha : p ∈ (extChartAt I a).source) (hp : Y p ∈ O) :
    ∃ (F : E → X) (U : Set E), IsOpen U ∧ extChartAt I a p ∈ U ∧
      ContDiffOn ℝ ∞ F U ∧ ∀ q ∈ (extChartAt I a).source, extChartAt I a q ∈ U →
        Y q ∈ O ∧ F (extChartAt I a q) = L (Y q) := by
  obtain ⟨c,χ,hχ,hs,he⟩ := h.flatten s (Y p)
  let b := (Y p).val
  have hb := mem_extChartAt_source (I := I) b
  obtain ⟨f,U,D⟩ := hY p a b ha hb
  obtain ⟨φ,V,hV,hm,hφ,hφ'⟩ := c.forward b c.mem b hb
  let W := U ∩ f ⁻¹' V
  have hw : IsOpen W := D.smooth.continuousOn.isOpen_inter_preimage D.isOpen hV
  have hx : extChartAt I a p ∈ W := by
    refine ⟨D.mem,?_⟩
    rw [mem_preimage,D.agrees p ha D.mem]
    exact hm
  let Z (y : E) := (φ (f y)).2
  have hz : ContDiffOn ℝ ∞ Z W := (hφ.comp (D.smooth.mono inter_subset_left) inter_subset_right).snd
  have hz' (q) (hq : q ∈ (extChartAt I a).source) (h' : extChartAt I a q ∈ W) :
      Y q ∈ χ.source ∧ Z (extChartAt I a q) = χ (Y q) := by
    have hu : extChartAt I b (Y q).val ∈ V := by
      change extChartAt I b ((Temporal.inclusion J t s ∘ Y) q) ∈ V
      rw [← D.agrees q hq h'.1]
      exact h'.2
    obtain ⟨hc,he'⟩ := hφ' _ (D.mapsTo q hq h'.1) hu
    have hq' : Y q ∈ χ.source := by rw [hs]; exact hc
    exact ⟨hq',show (φ (f (extChartAt I a q))).2 = χ (Y q) by
      rw [D.agrees q hq h'.1,he']
      exact congrArg Prod.snd (he _ hq')⟩
  let A := χ.target ∩ χ.symm ⁻¹' O
  have ho : IsOpen A := χ.isOpen_inter_preimage_symm hO
  have HL : ContDiffOn ℝ ∞ (L ∘ χ.symm) A :=
    contMDiffOn_iff_contDiffOn.mp (hL.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left) inter_subset_right)
  refine ⟨(L ∘ χ.symm) ∘ Z,W ∩ Z ⁻¹' A,hz.continuousOn.isOpen_inter_preimage hw ho,
    ⟨hx,?_⟩,HL.comp (hz.mono inter_subset_left) inter_subset_right,?_⟩
  · obtain ⟨hc,he⟩ := hz' p ha hx
    rw [mem_preimage,he]
    exact ⟨χ.map_source hc,by rw [mem_preimage,χ.left_inv hc]; exact hp⟩
  · intro q hq h'
    obtain ⟨hc,he⟩ := hz' q hq h'.1
    have H : χ.symm (Z (extChartAt I a q)) = Y q := he ▸ χ.left_inv hc
    rw [Function.comp_apply,Function.comp_apply,H]
    exact ⟨H ▸ (show χ.symm (Z (extChartAt I a q)) ∈ O from h'.2.2),rfl⟩

end Curvature.Temporal.Space
