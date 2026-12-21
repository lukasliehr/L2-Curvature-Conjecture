import Curvature.Registration.TerminalStart.Boundary
import Curvature.Registration.TerminalSetting.Construction.Shift

/-!
# Common labels for the two original zero faces

The patch for st:fd034-2:terminal-start is exactly the inverse
image of the open cap ball of radius R₀ + θ. Its reference image
is open in the relative boundary, by the zero-level chart.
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

def terminalPatch : Opens d.TopLeaf :=
  ⟨d.original ⁻¹' d.U,d.U_open.preimage d.original_smooth.continuous⟩

def referenceLabel (x : d.terminalPatch) : M' := (d.ψ (d.original x.val)).val

theorem label_embedding : Topology.IsEmbedding d.referenceLabel := by
  let m : d.terminalPatch → d.ψ.source := fun q =>
    ⟨d.original q.val,(show d.original q.val ∈ d.U from q.property).1⟩
  have hm : Topology.IsEmbedding m := by
    have hc : Continuous m :=
      continuous_induced_rng.mpr (d.original_smooth.continuous.comp continuous_subtype_val)
    exact Topology.IsEmbedding.of_comp hc continuous_subtype_val
      (d.capEquiv.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  exact Topology.IsEmbedding.subtypeVal.comp
    (Topology.IsEmbedding.subtypeVal.comp (d.ψ.toHomeomorphSourceTarget.isEmbedding.comp hm))

theorem label_relative (hs : p.σ = -1) :
    IsOpen ((Subtype.val : (I).boundary M' → M') ⁻¹' range d.referenceLabel) := by
  have ho : IsOpen (d.ψ '' d.U) := d.ψ.isOpen_image_of_subset_source d.U_open
    (fun _ hx => hx.1)
  obtain ⟨V,hV,hv⟩ := isOpen_induced_iff.mp ho
  have he : (Subtype.val : (I).boundary M' → M') ⁻¹' range d.referenceLabel =
      Subtype.val ⁻¹' (V ∩ d.reference.y.source) := by
    ext x
    constructor
    · rintro ⟨q,hq⟩
      change x.val ∈ V ∩ d.reference.y.source
      rw [← hq]
      have h : d.original q.val ∈ d.U := q.property
      refine ⟨?_,h.2.1⟩
      change d.ψ (d.original q.val) ∈ Subtype.val ⁻¹' V
      rw [hv]
      exact mem_image_of_mem d.ψ h
    · rintro ⟨hx,hx'⟩
      have ht := d.reference.terminal_boundary hs hx' x.property
      let q : Leaf J' τ d.c' := ⟨x.val,ht.trans d.zero'.symm⟩
      have hq : q ∈ d.ψ '' d.U := by rw [← hv]; exact hx
      obtain ⟨u,hu,he⟩ := hq
      refine ⟨⟨d.translated u,hu⟩,?_⟩
      exact congrArg Subtype.val he
  rw [he]
  exact (hV.inter d.reference.source_open).preimage continuous_subtype_val

theorem label_smooth : ContMDiff S I ∞ d.referenceLabel := by
  have hf : ContMDiff S S ∞ (d.original ∘ (Subtype.val : d.terminalPatch → d.TopLeaf)) :=
    d.original_smooth.comp contMDiff_subtype_val
  exact (d.reference.leaf d.c').comp (d.ψ_smooth.comp_contMDiff hf
    (fun q => (show d.original q.val ∈ d.U from q.property).1))

theorem label_time (q : d.terminalPatch) : τ (d.referenceLabel q) = 0 :=
  (d.ψ (d.original q.val)).property.trans d.zero'

theorem label_tangent (q : d.terminalPatch) (v : TangentSpace S q) :
    mfderiv S I d.referenceLabel q v =
      mfderiv S I (inclusion J' τ d.c') (d.ψ (d.original q.val))
        (mfderiv S S d.ψ (d.original q.val) (mfderiv S S d.original q.val v)) := by
  have hx : d.original q.val ∈ d.U := q.property
  have h₀ := d.original_smooth.mdifferentiable (by simp) q.val
  have h₁ := (d.ψ_smooth.contMDiffAt (d.ψ.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have h₂ := (d.reference.leaf d.c').mdifferentiable (by simp) (d.ψ (d.original q.val))
  have h₃ := (contMDiff_subtype_val («I» := S) (U := d.terminalPatch) (n := ∞) q
    ).mdifferentiableAt (by simp)
  have H := mfderiv_comp (f := (Subtype.val : d.terminalPatch → d.TopLeaf)) q
    (h₂.comp (f := d.ψ ∘ d.original) q.val (h₁.comp q.val h₀)) h₃
  rw [mfderiv_comp (f := d.ψ ∘ d.original) q.val h₂ (h₁.comp q.val h₀),
    mfderiv_comp q.val h₁ h₀,Harmonic.inclusion_derivative] at H
  exact DFunLike.congr_fun H v

set_option maxHeartbeats 600000 in
theorem label_first (q : d.terminalPatch) :
    inducedField S I d.referenceLabel g' q =
      inducedField S I (inclusion d.physical.forward.toDomain
        (d.physical.shift.clock t) d.forwardCap) g q.val := by
  have hx : d.original q.val ∈ d.U := q.property
  ext u v
  rw [inducedField_apply,d.label_tangent,d.label_tangent,← d.translated_first]
  erw [inducedField_apply,← d.first _ hx.1]
  rfl

set_option maxHeartbeats 600000 in
theorem label_second (q : d.terminalPatch) :
    Hypersurface.secondForm S I d.reference.metric.toSmoothMetric d.referenceLabel
        (fun z => normal I g' τ (d.referenceLabel z)) q =
      d.physical.translate.second d.forwardCap q.val := by
  have hx : d.original q.val ∈ d.U := q.property
  have hl := (d.reference.leaf d.c').mdifferentiable (by simp) (d.ψ (d.original q.val))
  ext u v
  rw [d.reference.metric.toSmoothMetric.level_secondForm d.reference.clock d.reference.timelike
    (d.label_smooth.mdifferentiable (by simp) q),d.label_tangent,d.label_tangent,
    ← d.translated_second]
  erw [inducedField_apply,← d.second _ hx.1,inducedField_apply,CapReference.k]
  exact (d.reference.metric.toSmoothMetric.level_secondForm d.reference.clock
    d.reference.timelike hl _ _).symm

theorem label_orthogonal (q : d.terminalPatch) (v : TangentSpace S q) :
    g' (d.referenceLabel q) (normal I g' τ (d.referenceLabel q))
      (mfderiv S I d.referenceLabel q v) = 0 := by
  apply d.reference.metric.normal_orthogonal
  have hh := mfderiv_comp_apply q (d.reference.clock.mdifferentiable (d.referenceLabel q))
    (d.label_smooth.mdifferentiable (by simp) q) v
  rw [show τ ∘ d.referenceLabel = (fun _ => 0) from funext d.label_time, mfderiv_const] at hh
  exact hh.symm

def referenceFace (hs : p.σ = -1) : Face d.terminalPatch M' (-1) where
  g := g'
  j := d.referenceLabel
  T q := normal I g' τ (d.referenceLabel q)
  o := d.reference.orientation
  sign := Or.inl rfl
  atlas := d.reference.atlas
  metric := d.reference.metric
  vacuum := d.reference.vacuum
  embedding := d.label_embedding
  smooth := d.label_smooth
  positive q v h := by
    rw [d.label_first]
    exact (d.physical.translate.slice_riemannian d.forwardCap).positive q.val v h
  boundary q := d.reference.boundary _ (d.label_time q)
  relative := d.label_relative hs
  unit q := normal_unit (d.reference.timelike _)
  normal := d.label_orthogonal
  future q := normal_future_oriented d.reference.orientation d.reference.timelike d.reference.past _
  inward q _ ha := d.reference.terminal_inward hs (d.label_time q) ha

abbrev sourceFace (hs : p.σ = -1) : Face d.terminalPatch M (-1) :=
  SmallGraph.physicalFace (d.physical.translate_smooth d.smooth)
    (d.physical.translate_vacuum d.vacuum) (d.cap_top hs) d.terminalPatch

theorem terminal_compatible (hs : p.σ = -1) : Compatible (d.sourceFace hs) (d.referenceFace hs) := by
  refine ⟨funext (fun q => ?_),funext (fun q => ?_)⟩
  · exact (SmallGraph.physicalFace_h _ _ _ _ q).trans (d.label_first q).symm
  · exact (SmallGraph.physicalFace_k _ _ _ _ q).trans (d.label_second q).symm

end MatchedData
end Curvature.Registration
