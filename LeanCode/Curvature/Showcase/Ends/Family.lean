import Curvature.Showcase.Ends.Weighted

/-!
# From an end atlas to an asymptotically flat family

Let `A` be a weighted continuous end atlas over a set `U` of times. Over every compact interval
`B ⊆ U` of times the slices `(S, γ s, κ s)` are asymptotically flat, continuously in time. The
charts are those of the atlas in the labels. The points of `B × S` outside their sources are the
labels of the core over `B`, which is compact, and the charts and their inverses are jointly
continuous since the atlas has one homeomorphism over all times. A relatively open window contains
a compact interval around each of its times, which gives the second direction of
`Represents.flat_iff` (`Represents.flat_of_endAtlas`).
-/

open Set Filter MeasureTheory Manifold IsManifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase.Ends

open Weighted (exterior)

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {U B : Set J}
    {A : h.EndAtlas U} {φ : ℝ → OpenPartialHomeomorph S E3}
    (hφ : ∀ r : U, φ r.val.val = labelChart P A r)

include hφ

theorem mem_family (r : U) (x : S) : x ∈ (φ r.val.val).source ↔ F (r.val.val,x) ∉ A.core := by
  rw [hφ]
  exact mem_labelChart r x

/-- The labels outside the sources of the charts are the labels of the core of the atlas. -/
theorem family_core (hB : B ⊆ U) :
    {p : ℝ × S | p.1 ∈ Subtype.val '' B ∧ p.2 ∉ (φ p.1).source} =
      (fun p : M => (t p,P.label p)) '' (A.core ∩ h.time ⁻¹' B) := by
  ext ⟨r,x⟩
  constructor
  · rintro ⟨⟨b,hb,rfl⟩,hx⟩
    have hc := not_not.mp (mt (mem_family hφ ⟨b,hB hb⟩ x).mpr hx)
    refine ⟨F (b.val,x),⟨hc,?_⟩,Prod.ext (P.level _ b.property x) (P.label_map b x)⟩
    rw [mem_preimage, time_point h P b x]
    exact hb
  · rintro ⟨p,⟨hp,hb⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine ⟨⟨h.time p,hb,rfl⟩,fun hx => (mem_family hφ ⟨h.time p,hB hb⟩ _).mp hx ?_⟩
    exact (point_label P h.slab.values p).symm ▸ hp

theorem family_compact (hB : B ⊆ U) (ho : B.OrdConnected) (hc : IsCompact B) :
    IsCompact {p : ℝ × S | p.1 ∈ Subtype.val '' B ∧ p.2 ∉ (φ p.1).source} := by
  rw [family_core hφ hB]
  exact (A.compact B hB ho hc).image (time_label_continuous h P)

omit hφ [IsManifold 𝓘₃ ∞ S] [FiniteDimensional ℝ E]
  [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
  [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)] in
theorem index_mem (hB : B ⊆ U) {r : ℝ} (hr : r ∈ Subtype.val '' B) :
    ∃ hJ : r ∈ J.carrier, (⟨r,hJ⟩ : J) ∈ U := by
  obtain ⟨b,hb,rfl⟩ := hr
  exact ⟨b.property,hB hb⟩

/-- The charts are jointly continuous in the time and the label. -/
theorem family_continuous (hB : B ⊆ U) :
    ContinuousOn (fun p : ℝ × S => φ p.1 p.2)
      {p | p.1 ∈ Subtype.val '' B ∧ p.2 ∈ (φ p.1).source} := by
  rw [continuousOn_iff_continuous_restrict]
  let D := {p : ℝ × S | p.1 ∈ Subtype.val '' B ∧ p.2 ∈ (φ p.1).source}
  let r (p : D) : U :=
    ⟨⟨p.val.1,(index_mem hB p.property.1).choose⟩,(index_mem hB p.property.1).choose_spec⟩
  have cr : Continuous r := (continuous_subtype_val.fst.subtype_mk _).subtype_mk _
  have cF : Continuous fun p : D => F ((r p).val.val,p.val.2) :=
    P.homeo.continuous.comp ((continuous_subtype_val.comp cr).prodMk continuous_subtype_val.snd)
  have hD (p : D) : F ((r p).val.val,p.val.2) ∈ (h.time ⁻¹' U) \ A.core := by
    refine ⟨?_,(mem_family hφ (r p) p.val.2).mp p.property.2⟩
    rw [mem_preimage, time_point h P (r p).val]
    exact (r p).property
  have hc : Continuous fun p : D => (A.homeo ⟨F ((r p).val.val,p.val.2),hD p⟩).2.val :=
    continuous_subtype_val.comp (A.homeo.continuous.comp (cF.subtype_mk hD)).snd
  refine hc.congr fun p => (labelChart_apply (P := P) (r p) p.val.2 (hD p)).symm.trans ?_
  exact congrArg (fun χ : OpenPartialHomeomorph S E3 => χ p.val.2) (hφ (r p)).symm

/-- The inverse charts are jointly continuous in the time and the coordinates. -/
theorem family_symm_continuous [T2Space M] (hB : B ⊆ U) :
    ContinuousOn (fun p : ℝ × E3 => (φ p.1).symm p.2)
      ((Subtype.val '' B) ×ˢ {y | 1 < ‖y‖}) := by
  rw [continuousOn_iff_continuous_restrict]
  let D := (Subtype.val '' B) ×ˢ {y : E3 | 1 < ‖y‖}
  let r (p : D) : U :=
    ⟨⟨p.val.1,(index_mem hB p.property.1).choose⟩,(index_mem hB p.property.1).choose_spec⟩
  have cr : Continuous r := (continuous_subtype_val.fst.subtype_mk _).subtype_mk _
  let y (p : D) : exterior 1 := ⟨p.val.2,p.property.2⟩
  have cy : Continuous y := continuous_subtype_val.snd.subtype_mk _
  have hc : Continuous fun p : D => P.label (A.homeo.symm (r p,y p)).val :=
    (P.homeo.symm.continuous.comp
      (continuous_subtype_val.comp (A.homeo.symm.continuous.comp (cr.prodMk cy)))).snd
  refine hc.congr fun p => (labelChart_symm (r p) (y p)).symm.trans ?_
  exact congrArg (fun χ : OpenPartialHomeomorph S E3 => χ.symm p.val.2) (hφ (r p)).symm

omit hφ
variable [IsManifold I ∞ M] {T : ℝ} {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}

/-- Over every compact interval of times in the window of a weighted continuous end atlas the slices
are asymptotically flat, continuously in time. -/
theorem flatFamily [T2Space M] (R : Represents h P T n γ κ) (A : h.EndAtlas U)
    (hA : A.WeightedContinuous) (hB : B ⊆ U) (ho : B.OrdConnected) (hc : IsCompact B) :
    FlatFamily (Subtype.val '' B) (fun s => (γ s).inner) κ := by
  obtain ⟨s₀,hs₀⟩ := A.nonempty
  let e : U → ℝ := fun r => r.val.val
  have he : Topology.IsEmbedding e :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  let φ : ℝ → OpenPartialHomeomorph S E3 :=
    Function.extend e (labelChart P A) fun _ => labelChart P A ⟨s₀,hs₀⟩
  have hφ (r : U) : φ r.val.val = labelChart P A r := he.injective.extend_apply _ _ r
  obtain ⟨hm,hk,cm,ck⟩ := (weighted_labels_iff R hφ).mp hA
  refine ⟨φ,?_,family_compact hφ hB ho hc,family_continuous hφ hB,
    family_symm_continuous hφ hB,?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    let r : U := ⟨b,hB hb⟩
    let c : EndChart S := (A.slice r).pull (P.diffeo h b)
    have hr : φ b.val = c.chart := hφ r
    refine ⟨hr ▸ c.atlas,?_,hr ▸ c.target,hm r,hk r⟩
    rw [hr, c.source, compl_compl]
    exact c.compact
  · rintro _ ⟨b,hb,rfl⟩ i j
    have hn : 𝓝[Subtype.val '' B] b.val ≤ map e (𝓝 (⟨b,hB hb⟩ : U)) := by
      rw [he.map_nhds_eq]
      refine nhdsWithin_mono _ ?_
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨⟨a,hB ha⟩,rfl⟩
    exact ⟨Tendsto.mono_left (tendsto_map'_iff.mpr (cm ⟨b,hB hb⟩ i j)) hn,
      Tendsto.mono_left (tendsto_map'_iff.mpr (ck ⟨b,hB hb⟩ i j)) hn⟩

end Curvature.Showcase.Ends

namespace Curvature.Showcase.Represents

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}

/-- If near every time the spacetime has a weighted continuous end atlas over a relatively open
window, then its slices are asymptotically flat, continuously in time near every time. -/
theorem flat_of_endAtlas (R : Represents h P T n γ κ)
    (hA : ∀ s : J, ∃ U : J.toInterval.Window, s ∈ U.carrier ∧
      ∃ A : h.EndAtlas U.carrier, A.WeightedContinuous) :
    ∀ s ∈ Icc 0 T, ∃ ε > 0,
      FlatFamily (Icc 0 T ∩ Icc (s - ε) (s + ε)) (fun s => (γ s).inner) κ := by
  intro s hs
  have hsJ : s ∈ J.carrier := R.carrier.ge hs
  obtain ⟨U,hU,A,hw⟩ := hA ⟨s,hsJ⟩
  obtain ⟨ε,hε,hb⟩ := _root_.Metric.isOpen_iff.mp U.isOpen ⟨s,hsJ⟩ hU
  refine ⟨ε / 2,half_pos hε,?_⟩
  let B : Set J := Subtype.val ⁻¹' Icc (s - ε / 2) (s + ε / 2)
  have hB : B ⊆ U.carrier := by
    intro r hr
    have h₁ : s - ε / 2 ≤ r.val := hr.1
    have h₂ : r.val ≤ s + ε / 2 := hr.2
    refine hb ?_
    rw [_root_.Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hi : B.OrdConnected :=
    ⟨fun a ha b hb c hc => ⟨le_trans ha.1 hc.1,le_trans hc.2 hb.2⟩⟩
  have hJ : IsClosed J.carrier := R.carrier ▸ isClosed_Icc
  have hc : IsCompact B := hJ.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  have he : Subtype.val '' B = Icc 0 T ∩ Icc (s - ε / 2) (s + ε / 2) := by
    rw [Subtype.image_preimage_coe, R.carrier]
  exact he ▸ Ends.flatFamily R A hw hB hi hc

/-- One weighted continuous end atlas over the whole interval gives one continuous family of ends
over `[0,T]`. -/
theorem flatFamily_of_endAtlas (R : Represents h P T n γ κ) {A : h.EndAtlas univ}
    (hA : A.WeightedContinuous) : FlatFamily (Icc 0 T) (fun s => (γ s).inner) κ := by
  have hJ : IsCompact J.carrier := R.carrier ▸ isCompact_Icc
  have he : Subtype.val '' (univ : Set J) = Icc 0 T := by
    rw [image_univ, Subtype.range_val, R.carrier]
  exact he ▸ Ends.flatFamily R A hA subset_rfl ordConnected_univ
    (isCompact_iff_isCompact_univ.mp hJ)

end Curvature.Showcase.Represents
