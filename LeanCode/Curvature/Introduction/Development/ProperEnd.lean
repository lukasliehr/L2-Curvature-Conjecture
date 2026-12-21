import Curvature.Introduction.Development.Atlas
import Curvature.Green.EndCores

/-!
# A common exterior on a compact window of the clock

Lemma `st:main:proper-end:window`. Exclude the labels of the base
cap, the slab core and the moving sphere. Every remaining label has
a continuous radial coordinate on the whole interval and cannot cross
the sphere. The base time can be any point of a nonempty interval.
-/

open Filter Set Metric IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
open Weighted (exterior)
open Green (endCap endTail)

local notation "S" => 𝓘(ℝ,X)
variable {J : Time.Forward} {U B : Set J} {R : ℝ}

private theorem interval_preconnected (ho : B.OrdConnected) : IsPreconnected B := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  apply Set.OrdConnected.isPreconnected
  constructor
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ r hr
  let s : J := ⟨r, J.connected.out a.property b.property hr⟩
  exact ⟨s, ho.out ha hb (show s ∈ Icc a b from ⟨hr.1, hr.2⟩), rfl⟩

private theorem sphere_labels {N : Type*} [TopologicalSpace N] (hb : B ⊆ U)
    (hc : IsCompact B) (hR : 1 < R) {f : U × exterior 1 → N} (hf : Continuous f) :
    ∃ K : Set N, IsCompact K ∧
      ∀ s : B, ∀ y : exterior 1, ‖y.val‖ = R → f (Set.inclusion hb s, y) ∈ K := by
  let T := sphere (0 : X) R
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hc
  letI : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have ht : T ⊆ (exterior 1 : Set X) := fun _ hy =>
    hR.trans_eq (mem_sphere_zero_iff_norm.mp hy).symm
  let q : B × T → U × exterior 1 := fun z => (Set.inclusion hb z.1, Set.inclusion ht z.2)
  have hq : Continuous q := ((continuous_inclusion hb).comp continuous_fst).prodMk
    ((continuous_inclusion ht).comp continuous_snd)
  exact ⟨range (f ∘ q), isCompact_range (hf.comp hq), fun s y hy =>
    ⟨(s, ⟨y.val, mem_sphere_zero_iff_norm.mpr hy⟩), rfl⟩⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {A : d.space.EndAtlas U}

/-- Compactness on each individual slice, using its own complete metric. -/
theorem end_cap_compact (w : A.WeightedContinuous) (s : U) (hR : 1 < R) :
    IsCompact (endCap (A.slice s).chart R) := by
  let e := d.product.diffeo d.space s.val
  letI : ConnectedSpace (Leaf J.toDomain t s.val) := e.surjective.connectedSpace e.continuous
  exact (Green.endChart_cores (A.slice s) (d.space.slab.slice_metric s.val) (d.complete s.val)
    (w.metric s) hR).1

/-- The exterior condition in the leaf and its ambient formulation. -/
theorem endTail_iff_ambient (A : d.space.EndAtlas U) (s : U) (x : D.M) (hR : 1 < R) :
    d.product.map s.val x ∈ endTail (A.slice s).chart R ↔
      F (s.val.val, x) ∈ Temporal.inclusion J.toDomain t s.val ''
        ((A.slice s).chart.symm '' (exterior R : Set X)) := by
  have he := (Green.end_images (A.slice s).target hR).1
  have ht := compl_injective he
  rw [ht]
  constructor
  · exact fun hp => ⟨d.product.map s.val x, hp, rfl⟩
  rintro ⟨p, hp, he⟩
  have heq : p = d.product.map s.val x := Subtype.ext he
  rwa [← heq]

/-- One compact set suffices for all times in the subinterval. -/
theorem proper_end_window (w : A.WeightedContinuous) (hb : B ⊆ U)
    (ho : B.OrdConnected) (hc : IsCompact B) (hR : 1 < R) :
    ∃ C : Set D.M, IsCompact C ∧ ∀ s : B, ∀ x ∉ C,
      d.product.map s.val x ∈ endTail (A.slice (Set.inclusion hb s)).chart R := by
  rcases B.eq_empty_or_nonempty with h | ⟨s₀, hs₀⟩
  · exact ⟨∅, isCompact_empty, fun s => False.elim (h ▸ s.property : s.val ∈ (∅ : Set J))⟩
  let s₀' : B := ⟨s₀, hs₀⟩
  let u := Set.inclusion hb
  let c := A.slice (u s₀')
  let P := d.product.label
  have hP : Continuous P := d.product.homeo.symm.continuous.snd
  let base := (fun p : Leaf J.toDomain t s₀ => P p.val) '' endCap c.chart R
  have hb₀ : IsCompact base :=
    (d.end_cap_compact w (u s₀') hR).image (hP.comp continuous_subtype_val)
  let core := P '' (A.core ∩ d.space.time ⁻¹' B)
  have hk : IsCompact core := (A.compact B hb ho hc).image hP
  obtain ⟨K, hK, hS⟩ := sphere_labels hb hc hR
    (hP.comp (continuous_subtype_val.comp A.homeo.symm.continuous))
  refine ⟨base ∪ core ∪ K, (hb₀.union hk).union hK, ?_⟩
  intro s x hx
  have hmem (r : B) : d.space.time (F (r.val.val, x)) = r.val :=
    d.space.time_leaf _ (d.product.map r.val x)
  have havoid (r : B) : F (r.val.val, x) ∉ A.core := by
    intro hp
    apply hx
    refine Or.inl (Or.inr ⟨_, ⟨hp, ?_⟩, d.product.label_map r.val x⟩)
    rw [mem_preimage, hmem]
    exact r.property
  let p : B → ↥((d.space.time ⁻¹' U) \ A.core) := fun r =>
    ⟨F (r.val.val, x), by rw [mem_preimage, hmem]; exact hb r.property, havoid r⟩
  have hp : Continuous p := (d.product.homeo.continuous.comp
    (continuous_subtype_val.prodMk (continuous_const (y := x)))).subtype_mk _
  let radius : B → ℝ := fun r => ‖(A.phi (p r)).val‖
  have hr : Continuous radius := (continuous_subtype_val.comp (A.continuous_phi.comp hp)).norm
  have hne (r : B) : radius r ≠ R := by
    intro he
    have hh := hS r (A.phi (p r)) he
    have heq : (u r, A.phi (p r)) = A.homeo (p r) :=
      Prod.ext (Subtype.ext ((A.clock _).trans (hmem r)).symm) rfl
    change P (A.homeo.symm (u r, A.phi (p r))).val ∈ K at hh
    rw [heq, A.homeo.symm_apply_apply] at hh
    exact hx (Or.inr ((d.product.label_map r.val x) ▸ hh))
  have htail (r : B) :
      d.product.map r.val x ∈ endTail (A.slice (u r)).chart R ↔ R < radius r := by
    let q : A.leafDomain (u r) := ⟨d.product.map r.val x, havoid r⟩
    have hq : d.product.map r.val x ∈ (A.slice (u r)).chart.source := by
      rw [(A.slice (u r)).source, A.slice_core]
      exact havoid r
    rw [endTail, mem_inter_iff, and_iff_right hq, mem_preimage, A.compatible (u r) q]
    rfl
  have hstart : R < radius s₀' := by
    apply (htail s₀').mp
    by_contra hn
    exact hx (Or.inl (Or.inl ⟨d.product.map s₀ x, hn, d.product.label_map s₀ x⟩))
  apply (htail s).mpr
  letI : PreconnectedSpace B := Subtype.preconnectedSpace (interval_preconnected ho)
  by_contra! hle
  obtain ⟨r, he⟩ := intermediate_value_univ s s₀' hr ⟨hle, hstart.le⟩
  exact hne r he

end Curvature.Development
