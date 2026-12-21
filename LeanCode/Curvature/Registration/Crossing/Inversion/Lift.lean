import Curvature.Registration.Crossing.Inversion.Limit
import Curvature.Registration.Crossing.Closure

/-!
# Lifting the full lower rim

For `sc:registration:crossing-cap`, the compact coordinate image
contains every lower rim point. A preimage in the compact closure
has a clock chart, so it is the full limit along the original domain.
These limits give a continuous section over the enlarged domain.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.Crossing
open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {R₀ Cb b T : ℝ} {M : Type*} [TopologicalSpace M] {t : M → ℝ} {Y : M → Einstein.X}
    {ψ : Model → M} {η : Model → ℝ}

theorem column_mem (hr : Radius R₀ Cb b T) {x : X} (hx : x ∈ closedBall (0:X) (radius R₀ Cb T b))
    {s : ℝ} (hs : s ∈ Ioc b T) : (s,x) ∈ graphDomain b T (radius R₀ Cb T) := by
  have hh : ‖x‖ ≤ radius R₀ Cb T b := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  exact ⟨hs,hh.trans_lt (hr.increasing hs.1)⟩

theorem column_tendsto (hr : Radius R₀ Cb b T) {x : X}
    (hx : x ∈ closedBall (0:X) (radius R₀ Cb T b)) :
    Tendsto (fun s => (s,x)) (𝓝[>] b) (𝓝[graphDomain b T (radius R₀ Cb T)] (b,x)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousWithinAt.tendsto,
    by filter_upwards [Ioc_mem_nhdsGT hr.lower.2] with s hs using column_mem hr hx hs⟩

theorem edge_closure (hr : Radius R₀ Cb b T) :
    edgeDomain b T (radius R₀ Cb T) ⊆ closure (graphDomain b T (radius R₀ Cb T)) := by
  rintro ⟨s,x⟩ (hz|⟨hs,hx⟩)
  · exact subset_closure hz
  · change s = b at hs
    subst s
    exact mem_closure_iff_nhdsWithin_neBot.mpr (column_tendsto hr hx).neBot

theorem preimage (hr : Radius R₀ Cb b T) (hg : SectionOn t Y ψ η (graphDomain b T (radius R₀ Cb T)))
    (hf : Continuous (coordinates t Y)) (hc : IsCompact (closure (lowerBranch b T (radius R₀ Cb T) ψ)))
    {x : X} (hx : x ∈ closedBall (0:X) (radius R₀ Cb T b)) :
    ∃ p ∈ closure (lowerBranch b T (radius R₀ Cb T) ψ), coordinates t Y p = (b,x) := by
  have hmid : b < (b+T)/2 := by linarith [hr.lower.2]
  have hl : Tendsto (fun s => (s,x)) (𝓝[>] b) (𝓝 (b,x)) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto
  apply (hc.image hf).isClosed.mem_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT hmid] with s hs
  have hz := column_mem hr hx (s := s) ⟨hs.1,by linarith [hs.2,hr.lower.2]⟩
  exact ⟨_,subset_closure ⟨(s,x),⟨hz,hs.2⟩,rfl⟩,hg.left (s,x) hz⟩

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {F : ℝ × N → M} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X} {Γ C : ℝ}

theorem lift (P : Physical I g J t F 0 T γ) (hs : P.Smooth)
    (hY : ContMDiff I B ∞ Y) (he : HasChartExtensions I B Y) (h₀ : FutureAxis G N₀ U₁)
    (hr : Radius R₀ Cb b T) (gr : SectionOn t Y ψ η (graphDomain b T (radius R₀ Cb T)))
    (hc : IsCompact (closure (lowerBranch b T (radius R₀ Cb T) ψ)))
    (hd : ∀ z ∈ graphDomain b T (radius R₀ Cb T), ClosedData I g t Y L G N₀ U₁ Q Γ C (ψ z))
    (hf : ∀ p ∈ closure (lowerBranch b T (radius R₀ Cb T) ψ),
      ClosedData I g t Y L G N₀ U₁ Q Γ C p) :
    ∃ ψ' : Model → M, ContinuousOn ψ' (edgeDomain b T (radius R₀ Cb T)) ∧
      EqOn ψ' ψ (graphDomain b T (radius R₀ Cb T)) ∧
      ∀ z ∈ edgeDomain b T (radius R₀ Cb T),
        coordinates t Y (ψ' z) = z ∧ ClosedData I g t Y L G N₀ U₁ Q Γ C (ψ' z) ∧
        Tendsto ψ (𝓝[graphDomain b T (radius R₀ Cb T)] z) (𝓝 (ψ' z)) := by
  let D := graphDomain b T (radius R₀ Cb T)
  let W := edgeDomain b T (radius R₀ Cb T)
  have ht : D ⊆ J.carrier ×ˢ univ := by
    rw [P.interval]
    exact fun _ hz => ⟨⟨hr.lower.1.trans hz.1.1.le,hz.1.2⟩,trivial⟩
  have hub : closure (lowerBranch b T (radius R₀ Cb T) ψ) ⊆ closure (ψ '' D) :=
    closure_mono (image_mono inter_subset_left)
  have hh (z) (hz : z ∈ W) :
      ∃ p, coordinates t Y p = z ∧ ClosedData I g t Y L G N₀ U₁ Q Γ C p ∧
        Tendsto ψ (𝓝[D] z) (𝓝 p) := by
    obtain ⟨s,x⟩ := z
    rcases hz with hz|⟨hz,hx⟩
    · exact ⟨ψ (s,x),gr.left (s,x) hz,hd _ hz,(gr.continuous _ hz).tendsto⟩
    change s = b at hz
    subst s
    obtain ⟨p,hp,hq⟩ := preimage hr gr (coordinates_smooth hs.1.clock hY).continuous hc hx
    obtain ⟨c,heq⟩ := P.clock_inverse hs (spatial_extensions he)
      (ClosedData.coordinates_invertible P hY h₀ (hf p hp))
    refine ⟨p,hq,hf p hp,?_⟩
    rw [← hq]
    exact branch_limit gr (convex_graph _ _ _ _) ht (hub hp) c heq
  letI : Nonempty M := ⟨ψ 0⟩
  letI := FiniteDimensional.proper ℝ E
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  choose! ψ' hψ using hh
  refine ⟨ψ',continuous_of_dense_limits (edge_closure hr) (fun z hz => (hψ z hz).2.2),?_,hψ⟩
  intro z hz
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (show z ∈ closure D from subset_closure hz)
  exact tendsto_nhds_unique (hψ _ (graph_subset_edge hz)).2.2 (gr.continuous _ hz).tendsto

end Curvature.Registration.Crossing
