import Curvature.Geometry.NormalProduct.Orbit

/-!
# Gluing orbit intervals

For `st:main:normal-product`, work with intervals relatively open in
the clock domain. The derivative constraint is local on these intervals
even at an included time endpoint. Agreements on overlaps therefore
allow unions without a separate differentiability argument at joins.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ}
    {D D' : Set ℝ} {γ η : ℝ → M} {s : ℝ} {p q : M}

namespace Orbit

/-- An orbit interval relatively open in the clock domain. -/
structure Window (J : Time.Domain) (D : Set ℝ) : Prop where
  subset : D ⊆ J.carrier
  connected : D.OrdConnected
  near : ∀ s ∈ D, D ∈ 𝓝[J.carrier] s

namespace Window

theorem of_open (J : Time.Domain) (ho : IsOpen D) (hc : D.OrdConnected) :
    Window J (D ∩ J.carrier) :=
  ⟨inter_subset_right,hc.inter J.connected,fun _ hs =>
    inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hs.1)) self_mem_nhdsWithin⟩

theorem unique (h : Window J D) : UniqueDiffOn ℝ D := fun _ hx =>
  ((J.uniqueDiff _ (h.subset hx)).inter' (h.near _ hx)).mono inter_subset_right

theorem proper (h : Window J D) (hs : s ∈ D) : ∃ a ∈ D, ∃ b ∈ D, a < b := by
  have hn := accPt_principal_iff_nhdsWithin.mp (h.unique _ hs).accPt
  obtain ⟨u,hu⟩ := Filter.nonempty_of_mem
    (self_mem_nhdsWithin (a := s) (s := D \ {s}))
  exact Set.Nontrivial.exists_lt (show D.Nontrivial from ⟨u,hu.1,s,hs,hu.2⟩)

theorem union (h : Window J D) (h' : Window J D') (hs : s ∈ D) (hs' : s ∈ D') :
    Window J (D ∪ D') := by
  refine ⟨union_subset h.subset h'.subset,
    (IsPreconnected.union s hs hs' h.connected.isPreconnected h'.connected.isPreconnected).ordConnected,?_⟩
  rintro r (hr|hr)
  · exact mem_of_superset (h.near _ hr) subset_union_left
  · exact mem_of_superset (h'.near _ hr) subset_union_right

end Window

theorem of_local (h : Window J D)
    (hl : ∀ s ∈ D, ∃ K : Set ℝ, s ∈ K ∧ K ∈ 𝓝[J.carrier] s ∧ Orbit I g t K γ) :
    Orbit I g t D γ := by
  have near (s) (hs : s ∈ D) : ∃ K : Set ℝ, s ∈ K ∧ K ∈ 𝓝[D] s ∧ Orbit I g t K γ := by
    obtain ⟨K,hK,hm,ho⟩ := hl _ hs
    exact ⟨K,hK,nhdsWithin_mono _ h.subset hm,ho⟩
  constructor
  · intro s hs
    obtain ⟨K,hK,hm,ho⟩ := near _ hs
    exact (ho.path _ hK).mono_of_mem_nhdsWithin hm
  · intro s hs
    obtain ⟨_,hK,_,ho⟩ := near _ hs
    exact ho.level _ hK
  · intro s hs
    obtain ⟨K,hK,hm,ho⟩ := near _ hs
    have hd := ho.path.mdifferentiableOn one_ne_zero _ hK
    rw [hd.mfderivWithin_mono_of_mem_nhdsWithin (h.unique.uniqueMDiffOn _ hs) hm,ho.velocity _ hK]

theorem glue (h : Orbit I g t D γ) (h' : Orbit I g t D' η)
    (hw : Window J D) (hw' : Window J D') (hs : s ∈ D) (hs' : s ∈ D')
    (he : EqOn γ η (D ∩ D')) :
    ∃ ζ, Orbit I g t (D ∪ D') ζ ∧ EqOn ζ γ D ∧ EqOn ζ η D' := by
  classical
  let ζ := D.piecewise γ η
  have h₁ : EqOn ζ γ D := D.piecewise_eqOn γ η
  have h₂ : EqOn ζ η D' := by
    intro u hu
    by_cases hD : u ∈ D
    · exact (h₁ hD).trans (he ⟨hD,hu⟩)
    · exact D.piecewise_eqOn_compl γ η hD
  refine ⟨ζ,of_local (hw.union hw' hs hs') ?_,h₁,h₂⟩
  rintro u (hu|hu)
  · exact ⟨D,hu,hw.near _ hu,h.congr h₁⟩
  · exact ⟨D',hu,hw'.near _ hu,h'.congr h₂⟩

end Orbit
end Curvature.Temporal
