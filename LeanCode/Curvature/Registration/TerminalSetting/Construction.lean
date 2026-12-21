import Curvature.Registration.TerminalSetting.Construction.Shift
import Curvature.Analysis.Partition

/-!
# The registration setting on the comparison box

Lemma 32.18 (`st:fd034-2:terminal-start`). The reference cutoff
itself gives the outer compact set by its closed support. The
terminal cutoff is constructed on the translated leaf using the
compact inverse image of the larger spatial ball.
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

private theorem target_cutoff {Q V : Set Target}
    (hk : IsCompact Q) (ho : IsOpen V) (hs : Q ⊆ V) :
    ∃ (U : Set Target) (χ : Target → ℝ) (y : Target),
      IsOpen U ∧ Q ⊆ U ∧ closure U ⊆ tsupport χ ∧ ContDiff ℝ ∞ χ ∧
        EqOn χ 1 U ∧ IsCompact (tsupport χ) ∧ tsupport χ ⊆ V ∧ y ∉ tsupport χ := by
  obtain ⟨χ,hχ,_,hc,ht,⟨U,hu,hq,he⟩,_⟩ := euclidean_cutoff hk ho hs
  have hh : IsCompact (tsupport χ) := hc
  obtain ⟨y,hy⟩ := (ne_univ_iff_exists_notMem _).mp hh.ne_univ
  refine ⟨U,χ,y,hu,hq,closure_minimal ?_ (isClosed_tsupport _),hχ,he,hh,ht,hy⟩
  exact fun q h => subset_tsupport χ (show χ q ≠ 0 by rw [he q h]; exact one_ne_zero)

private theorem label_cutoff {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    {K U : Set Y} (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ κ : Y → ℝ, ContMDiff S 𝓘(ℝ,ℝ) ∞ κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ U ∧ ∀ᶠ q in 𝓝ˢ K, κ q = 1 := by
  letI : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace X Y
  obtain ⟨B,hb,hi,hu⟩ := exists_compact_between hk ho hs
  obtain ⟨κ,h₁,h₀,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior S (n := ⊤)
    hk.isClosed hi
  have h : tsupport κ ⊆ B :=
    closure_minimal (Function.support_subset_iff'.mpr h₀) hb.isClosed
  exact ⟨κ,κ.contMDiff,hb.of_isClosed_subset (isClosed_tsupport _) h,h.trans hu,h₁⟩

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

/-- Assemble the exact registration setting from the chosen extension
and the two induced form identities for the cap map. -/
theorem setup_exists (hs : p.σ = -1) (L : d.Extension) (f : d.TopLeaf → L.V)
    (hf : ∀ q ∈ d.original ⁻¹' d.U, (f q).val = d.capCoordinates (d.original q))
    (h₁ : ∀ q ∈ d.original ⁻¹' d.U, inducedField S D₄ f (d.model L).g q =
      inducedField S I (inclusion d.physical.forward.toDomain
        (d.physical.shift.clock t) d.forwardCap) g q)
    (h₂ : ∀ q ∈ d.original ⁻¹' d.U, inducedField S D₄ f (d.model L).k q =
      d.physical.translate.second d.forwardCap q) :
    ∃ Z : d.Setup L, Z.Q₁ = p.Q₁ ∧ Z.base = d.original ⁻¹' d.K p.R₃ ∧
      Z.U = d.original ⁻¹' d.U ∧ ∀ x ∈ Z.U, (Z.ψ x).val = d.capCoordinates (d.original x) := by
  have hv : p.Q₁ ⊆ (d.model L).V := by
    rw [model,L.reference_target]
    exact (p.Q₁_subset hs).trans L.contains
  obtain ⟨W,χ,y,hw,hi,ho,hχ,he,hc,ht,hy⟩ :=
    target_cutoff p.Q₁_compact (d.model L).V_open hv
  letI : SecondCountableTopology d.TopLeaf := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hk := d.original_compact p.R₃_lt.le
  have hu := d.U_open.preimage d.original_smooth.continuous
  have hsub : d.original ⁻¹' d.K p.R₃ ⊆ d.original ⁻¹' d.U :=
    preimage_mono (d.K_subset_U p.R₃_lt)
  obtain ⟨κ,hκ,hκc,hκs,hκ₁⟩ := label_cutoff hk hu hsub
  let Z : d.Setup L := {
    top := d.cap_top hs
    smooth := d.physical.translate_smooth d.smooth
    vacuum := d.physical.translate_vacuum d.vacuum
    Q₁ := p.Q₁
    Q₂ := tsupport χ
    U₁ := W
    compact₁ := p.Q₁_compact
    compact₂ := hc
    open₁ := hw
    inner := hi
    outer := ho
    chart := ht
    χ := χ
    χ_smooth := hχ
    χ_one := he
    χ_support := Subset.rfl
    out := y
    outside := hy
    U := d.original ⁻¹' d.U
    openSet := hu
    ψ := f
    embedding := d.cap_embedding L f hf
    ψ_smooth := d.cap_smooth L f hf
    image := d.cap_image L f
    zero := fun q hq => by
      change (f q).val 0 = 0
      rw [hf q hq]
      exact d.cap_time hq.2.1
    first := h₁
    second := h₂
    base := d.original ⁻¹' d.K p.R₃
    compact := hk
    subset := hsub
    κ := κ
    κ_smooth := hκ
    κ_compact := hκc
    κ_support := hκs
    κ_one := hκ₁ }
  exact ⟨Z,rfl,rfl,rfl,hf⟩

end MatchedData
end Curvature.Registration
