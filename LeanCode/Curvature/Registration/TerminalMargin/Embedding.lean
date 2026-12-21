import Curvature.Registration.TerminalMargin.Basic

/-!
# Embedding after restricting the spatial radius

For `st:registration:comparison-margin:terminal`, injectivity follows
from the strict height increments at fixed spatial coordinate. The
restriction to a compact intermediate region gives an embedding, in
particular on the smaller relatively open set.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.TerminalMargin
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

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
    {d : MatchedData p I g J t F γ I' g' J' τ}

local notation "T" => 𝓘(ℝ,Model)

variable (L : TerminalMargin d) {x : X} {z : Model}

def O := L.P '' L.U

theorem image_subset : L.O ⊆ L.P '' p.Eplus p.b₀ := image_mono L.subset

theorem open_set : IsOpen L.O := by
  obtain ⟨V,hV,he⟩ := L.relative
  have hh : L.O = (L.P '' p.Eplus p.b₀) ∩ Registration.coordinates t L.Y ⁻¹' V := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨mem_image_of_mem L.P (L.subset hz),?_⟩
      rw [mem_preimage,L.sectionOn.left z (L.subset hz)]
      exact (he.le hz).1
    · rintro ⟨⟨z,hz,rfl⟩,hm⟩
      rw [mem_preimage,L.sectionOn.left z hz] at hm
      exact ⟨z,he.ge ⟨hm,L.interval.ge hz.1,trivial⟩,rfl⟩
  rw [hh]
  exact L.open_image.inter (hV.preimage (coordinates_smooth d.smooth.1.clock L.regular).continuous)

theorem injective : InjOn L.Φ (L.P '' p.Eplus p.b₀) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  have hh := (L.value hu).symm.trans ((congrArg d.reference.y.toFun he).trans (L.value hv))
  exact congrArg L.P (L.columns.injective hu hv (Einstein.spacetime.injective hh))

private theorem embedding_of_compact {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] {K O : Set Y} {f : Y → Z} (hk : IsCompact K) (ho : O ⊆ K)
    (hc : ContinuousOn f K) (hi : InjOn f K) : Topology.IsEmbedding (O.restrict f) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have h := hc.restrict.isClosedEmbedding (fun x y h => Subtype.ext (hi x.property y.property h))
  have he : Topology.IsEmbedding (Set.inclusion ho) :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      (show Topology.IsEmbedding (Subtype.val : O → Y) from .subtypeVal)
  exact h.isEmbedding.comp he

theorem embedding : Topology.IsEmbedding (L.O.restrict L.Φ) := by
  have hk := p.domain_compact.image_of_continuousOn
    (L.sectionOn.continuous.mono p.compact_subset)
  have hs : L.P '' p.compactDomain ⊆ L.P '' p.Eplus p.b₀ := image_mono p.compact_subset
  exact embedding_of_compact hk (image_mono p.margin_subset)
    (L.isometry.smooth.continuousOn.mono hs) (L.injective.mono hs)

theorem embedding_isometry : IsometryOn I I' g g' L.O L.Φ :=
  L.isometry.restrict L.open_set L.image_subset

def back (q : M) := (t q,Einstein.spacePart (d.reference.y.toFun (L.Φ q)))

theorem back_eq : EqOn L.back (Registration.coordinates t L.Y) (L.P '' p.Eplus p.b₀) :=
  fun _ hq => Prod.ext rfl (L.chart_space hq)

theorem smooth_inverse : ContMDiffOn I T ∞ L.back L.O :=
  (coordinates_smooth d.smooth.1.clock L.regular).contMDiffOn.congr
    (L.back_eq.mono L.image_subset)

theorem diffeo : ContMDiffOn T I ∞ L.P L.U ∧ ContMDiffOn I T ∞ L.back L.O ∧
    MapsTo L.P L.U L.O ∧ MapsTo L.back L.O L.U ∧ InvOn L.P L.back L.O L.U := by
  have h (z) (hz : z ∈ L.U) : L.back (L.P z) = z :=
    (L.back_eq (mem_image_of_mem L.P (L.subset hz))).trans (L.sectionOn.left _ (L.subset hz))
  refine ⟨L.smooth.mono L.subset,L.smooth_inverse,mapsTo_image _ _,?_,?_,fun _ hz => h _ hz⟩
  · rintro _ ⟨z,hz,rfl⟩
    rwa [h z hz]
  · rintro _ ⟨z,hz,rfl⟩
    rw [h z hz]

theorem normal_speed (hz : z ∈ p.Eplus p.b₀) :
    ‖mvfderiv I (Einstein.spacePart ∘ d.reference.y.toFun ∘ L.Φ) (L.P z)
      (normalVelocity I g t (L.P z))‖ ≤ p.C₁ := by
  have he : Einstein.spacePart ∘ d.reference.y.toFun ∘ L.Φ =ᶠ[𝓝 (L.P z)] spatial L.Y :=
    (L.open_image.eventually_mem (mem_image_of_mem L.P hz)).mono fun _ h => L.chart_space h
  unfold mvfderiv
  rw [he.mfderiv_eq (I := I) (I' := S)]
  exact L.speed z hz

end Curvature.Registration.TerminalMargin
