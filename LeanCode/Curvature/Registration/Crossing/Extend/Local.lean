import Curvature.Registration.Graph

/-!
# Local inverse along a registered lift

For `sc:registration:crossing-cap`, continuity of a section identifies
it locally with a smooth relative clock inverse, including at the
terminal time and at a possible lower boundary.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Y : M → Einstein.X} {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ : Set Einstein.X} {ψ ψ' : Model → M} {η η' : Model → ℝ}
    {W : Set M} {R₀ Cb b T : ℝ}

variable {D : Set Model} {R : ℝ → ℝ}

theorem SectionOn.local_inverse (h : SectionOn t Y ψ η D) (P : Physical I g J t F 0 T γ)
    (hs : P.Smooth) (hY : ContMDiff I B ∞ Y) (he : HasChartExtensions I B Y)
    (h₀ : FutureAxis G N₀ U₁) (hr : ∀ z ∈ D, R1At I g t Y G N₀ U₁ (ψ z))
    (z : Model) (hz : z ∈ D) :
    ∃ c : Temporal.ClockChart I J t (ψ z), ⇑c.e = coordinates t Y ∧ z ∈ c.e.target ∧
      ∀ᶠ u in 𝓝[D] z, u ∈ c.e.target ∧ c.e.symm u = ψ u := by
  obtain ⟨c,hc⟩ := P.clock_inverse hs (spatial_extensions he)
    (P.coordinates_invertible hY h₀ (hr z hz))
  have hi (u) (hu : u ∈ D) (hm : ψ u ∈ c.e.source) :
      u ∈ c.e.target ∧ c.e.symm u = ψ u := by
    have hh : c.e (ψ u) = u := (congrFun hc _).trans (h.left u hu)
    exact ⟨hh ▸ c.e.map_source hm,(congrArg c.e.symm hh).symm.trans (c.e.left_inv hm)⟩
  refine ⟨c,hc,(hi z hz c.mem).1,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (h.continuous z hz).preimage_mem_nhdsWithin (c.open_source.mem_nhds c.mem)] with u hu hm
  exact hi u hu hm

theorem Graph.local_inverse (h : Graph I g t Y G N₀ U₁ b T R ψ η)
    (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (he : HasChartExtensions I B Y)
    (h₀ : FutureAxis G N₀ U₁) (z : Model) (hz : z ∈ graphDomain b T R) :
    ∃ c : Temporal.ClockChart I J t (ψ z), ⇑c.e = coordinates t Y ∧ z ∈ c.e.target ∧
      ∀ᶠ u in 𝓝[graphDomain b T R] z, u ∈ c.e.target ∧ c.e.symm u = ψ u :=
  h.toSectionOn.local_inverse P hs hY he h₀ (fun _ hu => h.atPoint hu) z hz

end Curvature.Registration
