import Curvature.Registration.TerminalStart.Face

/-!
# An original isometry at the common cap

In st:fd034-2:terminal-start the comparison is first obtained on the
given reference solution. Restrict its range to the given chart and
retain every point over the closed ball of radius R₂.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A₄" => 𝓘(ℝ,Model)

section General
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

namespace MatchedData
attribute [local instance] Change.charts Change.manifold

structure InitialMatch (d : MatchedData p I g J t F γ I' g' J' τ) where
  W : Set M
  Φ : M → M'
  isometry : IsometryOn I I' g g' W Φ
  neighborhood : ∀ q ∈ d.K p.R₂, q.val ∈ W
  image : MapsTo Φ W d.reference.y.source
  future : ∀ x ∈ W, ∀ v, d.physical.orientation.future x v →
    d.reference.orientation.future (Φ x) (mfderiv I I' Φ x v)
  cap : ∀ q : Leaf J t d.c, q.val ∈ W →
    q ∈ d.ψ.source ∧ Φ q.val = (d.ψ q).val ∧
      mfderiv I I' Φ q.val (normal I g t q.val) = normal I' g' τ (Φ q.val)

theorem translated_future (x : M) (v : TangentSpace I x) :
    d.physical.translate.orientation.future x v ↔ d.physical.orientation.future x v := by
  rw [d.physical.translate.future_iff,d.physical.future_iff]
  have hd : mvfderiv I (d.physical.shift.clock t) x = mvfderiv I t x :=
    (d.physical.translate_clock x).1
  rw [hd]

end MatchedData
end General

open Einstein.Cap (Half Face Compatible)
local notation "I" => (𝓡∂ 4)

variable {M N M' : Type*}
    [TopologicalSpace M] [ChartedSpace Half M]
    [TopologicalSpace M'] [ChartedSpace Half M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} [IsManifold I ∞ M']
    {g' : BilinearField I M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I g' J' τ)

namespace MatchedData
attribute [local instance] Change.charts Change.manifold

theorem terminal_match (hs : p.σ = -1) : Nonempty d.InitialMatch := by
  let K := (Subtype.val : d.terminalPatch → d.TopLeaf) ⁻¹' (d.original ⁻¹' d.K p.R₂)
  have hr := p.R₂_lt.trans p.R₃_lt
  have hsub : d.original ⁻¹' d.K p.R₂ ⊆ (d.terminalPatch : Set d.TopLeaf) :=
    preimage_mono (d.K_subset_U hr)
  have hk : IsCompact K := by
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset
      (by rw [Subtype.range_coe]; exact hsub)]
    exact d.original_compact hr.le
  obtain ⟨L⟩ := (d.terminal_compatible hs).matching hk
  have hh (q : Leaf J t d.c) (hq : q ∈ d.K p.R₂) : q.val ∈ L.source := by
    let x : d.terminalPatch := ⟨d.translated q,d.K_subset_U hr hq⟩
    exact L.left ⟨x,hq,rfl⟩
  have hz : d.capInverse 0 ∈ d.K p.R₂ :=
    d.capInverse_mem hr.le (by rw [norm_zero]; exact p.R_pos.le.trans p.R_lt.le)
  obtain ⟨e,H,he,_,_⟩ := L.representative ⟨_,hh _ hz⟩
  have hl (q : Leaf J t d.c) (hq : q.val ∈ e.source) :
      q ∈ d.U ∧ e q.val = (d.ψ q).val ∧
        mfderiv I I e q.val (normal I g t q.val) = normal I g' τ (e q.val) := by
    have hb : (I).IsBoundaryPoint q.val :=
      (d.physical.boundary _).mpr (Or.inr (q.property.trans
        (d.zero.trans (p.upper_terminal hs).symm)))
    obtain ⟨x,hx⟩ := H.source ⟨hq,hb⟩
    have heq : d.original x.val = q := Subtype.ext hx
    subst q
    have hv : e x.val.val = d.referenceLabel x := H.labels x hq
    have hn : mfderiv I I e x.val.val (normal I g (d.physical.shift.clock t) x.val.val) =
        normal I g' τ (d.referenceLabel x) := H.normal x hq
    refine ⟨x.property,hv,?_⟩
    change mfderiv I I e x.val.val (normal I g t x.val.val) = normal I g' τ (e x.val.val)
    rw [hv,← hn]
    exact congrArg (mfderiv I I e x.val.val) (d.physical.translate_clock x.val.val).2.2.2.symm
  let W := e.source ∩ e ⁻¹' d.reference.y.source
  have ho : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source d.reference.source_open
  refine ⟨⟨W,e,H.isometry.restrict ho inter_subset_left,?_,fun _ h => h.2,?_,?_⟩⟩
  · intro q hq
    have hm : q.val ∈ e.source := by rw [he]; exact hh q hq
    exact ⟨hm,show e q.val ∈ d.reference.y.source by rw [(hl q hm).2.1]; exact hq.2.1⟩
  · intro x hx v hv
    exact (H.future x hx.1 v).mp ((d.translated_future _ _).mpr hv)
  · intro q hq
    exact ⟨(hl q hq.1).1.1,(hl q hq.1).2⟩

end MatchedData
end Curvature.Registration
