import Curvature.Registration.TerminalSetting.Basic

/-!
# The cap map on the translated leaf

Lemma 32.18 (`st:fd034-2:terminal-start`). The time translation
induces a diffeomorphism of the two presentations of the same leaf.
On the cap patch a map into the open extension has its smoothness and
embedding determined by the prescribed labels.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

namespace MatchedData

private theorem relabel_leaf {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace X Y] {J : Time.Domain} {t : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] {a b : J} (h : a = b)
    (e : Y ≃ₘ^∞⟮S,S⟯ Leaf J t a) :
    ∃ e' : Y ≃ₘ^∞⟮S,S⟯ Leaf J t b, ∀ q, (e' q).val = (e q).val := by
  subst b
  exact ⟨e,fun _ => rfl⟩

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

attribute [local instance] Change.charts Change.manifold

theorem capEquiv_smooth : ContMDiff S S ∞ d.original ∧ ContMDiff S S ∞ d.translated := by
  obtain ⟨e,he⟩ := relabel_leaf (d.physical.shift.index.symm_apply_apply d.c)
    (d.physical.shift.relabel (t := t) d.forwardCap)
  have he₁ : ⇑e = d.original := funext fun q => Subtype.ext
    ((he q).trans (d.physical.shift.relabel_apply (t := t) d.forwardCap q))
  have he₂ : ⇑e.symm = d.translated := by
    funext q
    apply e.injective
    exact (e.apply_symm_apply q).trans (congrFun he₁ (d.translated q)).symm
  rw [← he₁,← he₂]
  exact ⟨e.contMDiff,e.symm.contMDiff⟩

theorem original_smooth : ContMDiff S S ∞ d.original := d.capEquiv_smooth.1

theorem translated_smooth : ContMDiff S S ∞ d.translated := d.capEquiv_smooth.2

theorem original_compact {r : ℝ} (hr : r ≤ p.R₀+p.θ) :
    IsCompact (d.original ⁻¹' d.K r) := by
  have he : d.original ⁻¹' d.K r = d.translated '' d.K r :=
    Set.ext fun q => ⟨fun hq => ⟨d.original q,hq,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact hx⟩
  rw [he]
  exact (d.K_compact hr).image d.translated_smooth.continuous

variable (L : d.Extension) (f : d.TopLeaf → L.V)

theorem cap_image : MapsTo f (d.original ⁻¹' d.U) (d.model L).y.source := by
  change MapsTo f _ (chartAt Target (d.origin L)).source
  rw [SmallGraph.IdentityChart.source]
  exact mapsTo_univ _ _

theorem cap_smooth (hf : ∀ q ∈ d.original ⁻¹' d.U,
    (f q).val = d.capCoordinates (d.original q)) :
    ContMDiffOn S D₄ ∞ f (d.original ⁻¹' d.U) := by
  have hc : ContMDiffOn S D₄ ∞ (Subtype.val ∘ f) (d.original ⁻¹' d.U) :=
    (d.capCoordinates_smooth.comp d.original_smooth.contMDiffOn
      (mapsTo_preimage _ _)).congr (fun q hq => hf q hq)
  exact fun q hq => (ContMDiffWithinAt.subtypeVal_comp_iff L.V f _ q).mp (hc q hq)

theorem cap_embedding (hf : ∀ q ∈ d.original ⁻¹' d.U,
    (f q).val = d.capCoordinates (d.original q)) :
    Topology.IsEmbedding ((d.original ⁻¹' d.U).restrict f) := by
  let m : (d.original ⁻¹' d.U) → d.capChart.source := fun q => ⟨d.original q,q.property⟩
  have hm : Topology.IsEmbedding m := by
    have hc : Continuous m :=
      continuous_induced_rng.mpr (d.original_smooth.continuous.comp continuous_subtype_val)
    exact Topology.IsEmbedding.of_comp hc continuous_subtype_val
      (d.capEquiv.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  have hl : Continuous (Einstein.spacePart ∘ (Subtype.val : L.V → Target)) :=
    Einstein.spacetime.symm.continuous.snd.comp continuous_subtype_val
  apply Topology.IsEmbedding.of_comp
    (continuousOn_iff_continuous_restrict.mp (d.cap_smooth L f hf).continuousOn) hl
  have he : (Einstein.spacePart ∘ (Subtype.val : L.V → Target)) ∘
      (d.original ⁻¹' d.U).restrict f = d.capChart ∘ Subtype.val ∘ m :=
    funext fun q => congrArg Einstein.spacePart (hf _ q.property)
  rw [he]
  exact Topology.IsEmbedding.subtypeVal.comp
    (d.capChart.toHomeomorphSourceTarget.isEmbedding.comp hm)

end MatchedData
end Curvature.Registration
