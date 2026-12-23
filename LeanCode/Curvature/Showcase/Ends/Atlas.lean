import Curvature.Showcase.Ends.Region

/-!
# From an asymptotically flat family to an end atlas

Let the slices `(S, γ s, κ s)` be asymptotically flat, continuously in time, over a set `K` of
times. Over every nonempty interval `U` of times in `K` the charts of the family give the region of
an end atlas. The chart of the leaf at the time `r` is the chart `φ r` of the labels, transported
by the diffeomorphism of `S` with this leaf. In the labels the atlas has the charts `φ r` again, so
its weighted continuity is the weighted condition of the family. With the open interval inside
`[s - ε, s + ε]` this gives the first direction of `Represents.flat_iff`
(`Represents.endAtlas_of_flat`).
-/

open Set Filter MeasureTheory Manifold IsManifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase.Ends

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S] [T2Space S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    (h : Temporal.Space I g J t) (P : Temporal.Parametrization I g J t F) {U : Set J}
    {K : Set ℝ} {φ : ℝ → OpenPartialHomeomorph S E3} (C : Charts K φ)
    (hK : ∀ r ∈ U, r.val ∈ K) (hJ : K ⊆ J.carrier) (hn : U.Nonempty) (ho : U.OrdConnected)
    {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}
    (hE : ∀ r ∈ K, IsEnd (φ r) (γ r).inner (κ r))

/-- The end atlas over the times `U` with the charts `φ r` of the labels. -/
def atlas : h.EndAtlas U where
  toEndRegion := region h P C hK hJ hn ho
  slice r := (hE r.val.val (hK _ r.property)).endChart.pull (P.diffeo h r.val).symm
  slice_core r := by
    ext p
    have hp : h.time p.val = r.val := h.time_leaf r.val p
    change (P.diffeo h r.val).symm p ∉ (φ r.val.val).source ↔
      h.time p.val ∈ U ∧ P.label p.val ∉ (φ (t p.val)).source
    rw [P.diffeo_symm_apply, hp, p.property]
    exact (and_iff_right r.property).symm
  compatible r p := by
    change φ r.val.val ((P.diffeo h r.val).symm p.val) = φ (t p.val.val) (P.label p.val.val)
    rw [P.diffeo_symm_apply, p.val.property]

/-- In the labels the charts of the atlas are the charts of the family. -/
theorem atlas_label (r : U) : φ r.val.val = labelChart P (atlas h P C hK hJ hn ho hE) r :=
  (IsometricPullback.chart_roundtrip (P.diffeo h r.val) (φ r.val.val)).symm

variable [IsManifold I ∞ M] {h P} {T : ℝ} {n : ℝ → S → ℝ}

/-- A family of slices which is asymptotically flat, continuously in time, over the times `K` has a
weighted continuous end atlas over every nonempty interval of times in `K`. -/
theorem exists_atlas (R : Represents h P T n γ κ) (hf : FlatFamily K (fun s => (γ s).inner) κ)
    (hK : ∀ r ∈ U, r.val ∈ K) (hJ : K ⊆ J.carrier) (hn : U.Nonempty) (ho : U.OrdConnected) :
    ∃ A : h.EndAtlas U, A.WeightedContinuous := by
  obtain ⟨φ,hE,hc,hφ,hψ,hw⟩ := hf
  have C : Charts K φ := ⟨fun r hr => (hE r hr).target,hc,hφ,hψ⟩
  have hl (s : U) : Tendsto (fun r : U => r.val.val) (𝓝 s) (𝓝[K] s.val.val) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_subtype_val.comp continuous_subtype_val).continuousAt,
        .of_forall fun r => hK _ r.property⟩
  refine ⟨atlas h P C hK hJ hn ho hE,
    (weighted_labels_iff R (atlas_label h P C hK hJ hn ho hE)).mpr ⟨?_,?_,?_,?_⟩⟩
  · exact fun r => (hE _ (hK _ r.property)).metric
  · exact fun r => (hE _ (hK _ r.property)).second
  · exact fun s i j => (hw _ (hK _ s.property) i j).1.comp (hl s)
  · exact fun s i j => (hw _ (hK _ s.property) i j).2.comp (hl s)

end Curvature.Showcase.Ends

namespace Curvature.Showcase.Represents

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S] [T2Space S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}

/-- If the slices are asymptotically flat, continuously in time near every time, then near every
time the spacetime has a weighted continuous end atlas over a relatively open window. -/
theorem endAtlas_of_flat (R : Represents h P T n γ κ)
    (hf : ∀ s ∈ Icc 0 T, ∃ ε > 0,
      FlatFamily (Icc 0 T ∩ Icc (s - ε) (s + ε)) (fun s => (γ s).inner) κ) :
    ∀ s : J, ∃ U : J.toInterval.Window, s ∈ U.carrier ∧
      ∃ A : h.EndAtlas U.carrier, A.WeightedContinuous := by
  intro s
  obtain ⟨ε,hε,hs⟩ := hf s.val (R.time_mem s)
  let U : Set J := {r | r.val ∈ Ioo (s.val - ε) (s.val + ε)}
  have hsU : s ∈ U := ⟨by linarith,by linarith⟩
  have hi : U.OrdConnected :=
    ⟨fun a ha b hb c hc => ⟨lt_of_lt_of_le ha.1 hc.1,lt_of_le_of_lt hc.2 hb.2⟩⟩
  refine ⟨⟨U,⟨s,hsU⟩,hi,isOpen_Ioo.preimage continuous_subtype_val⟩,hsU,?_⟩
  exact Ends.exists_atlas R hs (fun r hr => ⟨R.time_mem r,Ioo_subset_Icc_self hr⟩)
    (fun r hr => R.carrier.ge hr.1) ⟨s,hsU⟩ hi

end Curvature.Showcase.Represents
