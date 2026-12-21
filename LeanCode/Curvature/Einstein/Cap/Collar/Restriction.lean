import Curvature.Einstein.Cap.Collar.Basic

/-!
# A single width and open label patch near a compact set

The relative preimage of an open set under the given collar lifts
to an open set in the full product. The tube lemma then gives one
width valid for all labels of the compact set.

See `st:einstein-b:cap-matching:same-side`.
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

namespace Collar

theorem restrict (h : Collar A b V F) {b' : ℝ} (hb : 0 < b') (hle : b' ≤ b)
    {V' : Set N} (ho : IsOpen V') (hv : V' ⊆ V) : Collar A b' V' F := by
  have hw : window ε b' ⊆ window ε b :=
    fun _ hz => ⟨hz.1,hz.2.trans_le hle⟩
  have hs : box ε b' V' ⊆ box ε b V := prod_mono hw hv
  have hi : IsOpen ((Subtype.val : box ε b V → ℝ × N) ⁻¹' box ε b' V') := by
    have he : (Subtype.val : box ε b V → ℝ × N) ⁻¹' box ε b' V' =
        (fun z : box ε b V => ε * z.val.1) ⁻¹' Iio b' ∩
          (fun z : box ε b V => z.val.2) ⁻¹' V' := by
      ext z
      exact ⟨fun hz => ⟨hz.1.2,hz.2⟩,fun hz => ⟨⟨z.property.1.1,hz.1⟩,hz.2⟩⟩
    rw [he]
    exact (isOpen_Iio.preimage (continuous_const.mul continuous_subtype_val.fst)).inter
      (ho.preimage continuous_subtype_val.snd)
  refine ⟨hb,ho,h.embedding.comp (.inclusion hs hi),fun q hq => h.labels _ (hv hq),
    fun s ht q hq => h.boundary _ (hw ht) _ (hv hq),?_,?_⟩
  · intro χ hχ s ht q hq hq' a ha
    obtain ⟨f,U,hu,hm,hf,he⟩ := h.forward χ hχ s (hw ht) q (hv hq) hq' a ha
    exact ⟨f,U,hu,hm,hf,fun r hr y hy => he r (hw hr) y (hv hy)⟩
  · intro χ hχ s ht q hq hq' a ha
    obtain ⟨g,U,hu,hm,hg,he⟩ := h.inverse χ hχ s (hw ht) q (hv hq) hq' a ha
    exact ⟨g,U,hu,hm,hg,fun r hr y hy => he r (hw hr) y (hv hy)⟩

theorem shrink (h : Collar A b univ F) {K : Set N} (hK : IsCompact K)
    {O : Set M} (ho : IsOpen O) (hs : A.j '' K ⊆ O) :
    ∃ b' V, 0 < b' ∧ b' ≤ b ∧ IsOpen V ∧ K ⊆ V ∧ Collar A b' V F ∧
      F '' box ε b' V ⊆ O := by
  obtain ⟨U,hu,he⟩ := isOpen_induced_iff.mp (ho.preimage h.embedding.continuous)
  have he' (z) (hz : z ∈ box ε b (univ : Set N)) : z ∈ U ↔ F z ∈ O :=
    Set.ext_iff.mp he ⟨z,hz⟩
  have hs' : {0} ×ˢ K ⊆ U := by
    rintro ⟨s,q⟩ ⟨h0,hq⟩
    change s = 0 at h0
    subst s
    exact (he' _ ⟨zero_mem_window ε h.positive,mem_univ _⟩).mpr
      (hs ⟨q,hq,(h.labels q (mem_univ _)).symm⟩)
  obtain ⟨W,V,hw,hv,hm,hn,hi⟩ := generalized_tube_lemma isCompact_singleton hK hu hs'
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hm (mem_singleton _)))
  have hb := lt_min h.positive hr
  refine ⟨min b r,V,hb,min_le_left _ _,hv,hn,
    h.restrict hb (min_le_left _ _) hv (subset_univ _),?_⟩
  rintro _ ⟨⟨s,q⟩,⟨⟨h0,h1⟩,hq⟩,rfl⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h1
  have hW : s ∈ W := by
    apply hr'
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    rcases A.sign with rfl | rfl <;> constructor <;> linarith
  exact (he' (s,q) ⟨⟨h0,h1⟩,mem_univ _⟩).mp (hi ⟨hW,hq⟩)

end Collar

theorem empty_collars (h : Collar A b univ F) (B : Face N P ε) :
    ∃ F' : ℝ × N → P, 0 < b ∧ Collar A b ∅ F ∧ Collar B b ∅ F' ∧
      F '' box ε b ∅ = ∅ ∧ F' '' box ε b ∅ = ∅ := by
  refine ⟨fun z => B.j z.2,h.positive,.empty A h.positive _,.empty B h.positive _,?_⟩
  simp [box]

end Curvature.Einstein.Cap
