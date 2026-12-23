import Curvature.Showcase.Ends.Weighted

/-!
# The end region of a family of charts of the labels

Let `φ r` be charts of `S` for the times `r ∈ K` with target `{|y| > 1}`. Assume that the points of
`K × S` outside their sources form a compact set and that the charts and their inverses are jointly
continuous. Then over every interval `U` of times in `K` the points of the spacetime with labels
outside the sources are the core of an end region, with the homeomorphism
`F(r,x) ↦ (r, φ r x)` and the inverse `(r,y) ↦ F(r, (φ r)⁻¹ y)`.
-/

open Set Filter MeasureTheory Manifold IsManifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase.Ends

open Weighted (exterior)

local notation "𝓘₃" => 𝓘(ℝ, E3)

section Charts

variable {S : Type u} [TopologicalSpace S]

/-- The topological clauses of `FlatFamily` for the charts `φ` over the times `K`. -/
structure Charts (K : Set ℝ) (φ : ℝ → OpenPartialHomeomorph S E3) : Prop where
  target : ∀ r ∈ K, (φ r).target = {y | 1 < ‖y‖}
  compact : IsCompact {p : ℝ × S | p.1 ∈ K ∧ p.2 ∉ (φ p.1).source}
  forward : ContinuousOn (fun p : ℝ × S => φ p.1 p.2) {p | p.1 ∈ K ∧ p.2 ∈ (φ p.1).source}
  backward : ContinuousOn (fun p : ℝ × E3 => (φ p.1).symm p.2) (K ×ˢ {y | 1 < ‖y‖})

end Charts

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × S → M}
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]

/-- The points over the times `U` whose labels lie outside the source of the chart at their time. -/
def core (h : Temporal.Space I g J t) (P : Temporal.Parametrization I g J t F) (U : Set J)
    (φ : ℝ → OpenPartialHomeomorph S E3) : Set M :=
  {p | h.time p ∈ U ∧ P.label p ∉ (φ (t p)).source}

variable (h : Temporal.Space I g J t) (P : Temporal.Parametrization I g J t F) {U : Set J}
    {K : Set ℝ} {φ : ℝ → OpenPartialHomeomorph S E3}

theorem outer_label (p : ↥((h.time ⁻¹' U) \ core h P U φ)) :
    P.label p.val ∈ (φ (t p.val)).source :=
  not_not.mp fun hn => p.property.2 ⟨p.property.1,hn⟩

theorem outer_point (r : U) {y : E3} (hy : y ∈ (φ r.val.val).target) :
    F (r.val.val,(φ r.val.val).symm y) ∈ (h.time ⁻¹' U) \ core h P U φ := by
  refine ⟨?_,fun hc => hc.2 ?_⟩
  · rw [mem_preimage, time_point h P r.val]
    exact r.property
  · have hl : P.label (F (r.val.val,(φ r.val.val).symm y)) = (φ r.val.val).symm y :=
      P.label_map r.val _
    rw [hl, P.level _ r.val.property]
    exact (φ r.val.val).map_target hy

variable (C : Charts K φ) (hK : ∀ r ∈ U, r.val ∈ K)

include C hK

theorem outer_exterior (p : ↥((h.time ⁻¹' U) \ core h P U φ)) :
    φ (t p.val) (P.label p.val) ∈ exterior 1 := by
  have hp := (φ (t p.val)).map_source (outer_label h P p)
  rw [C.target (t p.val) (hK _ p.property.1)] at hp
  exact hp

/-- Outside the core a point is determined by its time and the coordinates of its label. -/
def outer : ↥((h.time ⁻¹' U) \ core h P U φ) ≃ₜ U × exterior 1 where
  toFun p := (⟨h.time p.val,p.property.1⟩,
    ⟨φ (t p.val) (P.label p.val),outer_exterior h P C hK p⟩)
  invFun z := ⟨F (z.1.val.val,(φ z.1.val.val).symm z.2.val),
    outer_point h P z.1 ((C.target _ (hK _ z.1.property)).symm ▸ z.2.property)⟩
  left_inv p := by
    refine Subtype.ext ?_
    change F (t p.val,(φ (t p.val)).symm (φ (t p.val) (P.label p.val))) = p.val
    rw [(φ (t p.val)).left_inv (outer_label h P p), point_label P h.slab.values]
  right_inv z := by
    have hy : z.2.val ∈ (φ z.1.val.val).target :=
      (C.target _ (hK _ z.1.property)).symm ▸ z.2.property
    refine Prod.ext (Subtype.ext (time_point h P z.1.val _)) (Subtype.ext ?_)
    have hl : P.label (F (z.1.val.val,(φ z.1.val.val).symm z.2.val)) =
        (φ z.1.val.val).symm z.2.val := P.label_map z.1.val _
    change φ (t (F (z.1.val.val,(φ z.1.val.val).symm z.2.val))) (P.label _) = z.2.val
    rw [hl, P.level _ z.1.val.property, (φ z.1.val.val).right_inv hy]
  continuous_toFun := by
    refine ((h.continuous_time.comp continuous_subtype_val).subtype_mk _).prodMk
      (Continuous.subtype_mk ?_ _)
    exact C.forward.comp_continuous
      ((time_label_continuous h P).comp continuous_subtype_val)
      fun p => ⟨hK _ p.property.1,outer_label h P p⟩
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hr : Continuous fun z : U × exterior 1 => z.1.val :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous fun z : U × exterior 1 => (φ z.1.val.val).symm z.2.val :=
      C.backward.comp_continuous
        ((continuous_subtype_val.comp hr).prodMk (continuous_subtype_val.comp continuous_snd))
        fun z => ⟨hK _ z.1.property,z.2.property⟩
    exact P.homeo.continuous.comp (hr.prodMk hy)

theorem core_closed [T2Space S] :
    IsClosed ((Subtype.val : (h.time ⁻¹' U) → M) ⁻¹' core h P U φ) := by
  have he : (Subtype.val : (h.time ⁻¹' U) → M) ⁻¹' core h P U φ =
      (fun p : h.time ⁻¹' U => (t p.val,P.label p.val)) ⁻¹'
        {p : ℝ × S | p.1 ∈ K ∧ p.2 ∉ (φ p.1).source} := by
    ext p
    exact ⟨fun hp => ⟨hK _ p.property,hp.2⟩,fun hp => ⟨p.property,hp.2⟩⟩
  rw [he]
  exact C.compact.isClosed.preimage ((time_label_continuous h P).comp continuous_subtype_val)

theorem core_compact (hJ : K ⊆ J.carrier) {B : Set J} (hB : B ⊆ U) (hc : IsCompact B) :
    IsCompact (core h P U φ ∩ h.time ⁻¹' B) := by
  let q : M → ℝ × S := fun p => (t p,P.label p)
  have he : q = Prod.map Subtype.val id ∘ P.homeo.symm :=
    funext fun p => Prod.ext (P.fst_inverse p).symm rfl
  have hq : Topology.IsInducing q := by
    rw [he]
    exact (Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id).comp
      P.homeo.symm.isInducing
  have hr : {p : ℝ × S | p.1 ∈ K ∧ p.2 ∉ (φ p.1).source} ⊆ range q := by
    rintro ⟨r,x⟩ ⟨hr,_⟩
    exact ⟨F (r,x),Prod.ext (P.level r (hJ hr) x) (P.label_map ⟨r,hJ hr⟩ x)⟩
  have hi : core h P U φ ∩ h.time ⁻¹' B =
      q ⁻¹' {p : ℝ × S | p.1 ∈ K ∧ p.2 ∉ (φ p.1).source} ∩ h.time ⁻¹' B := by
    ext p
    exact ⟨fun hp => ⟨⟨hK _ hp.1.1,hp.1.2⟩,hp.2⟩,fun hp => ⟨⟨hB hp.2,hp.1.2⟩,hp.2⟩⟩
  rw [hi]
  exact ((hq.isCompact_preimage_iff hr).mpr C.compact).inter_right
    (hc.isClosed.preimage h.continuous_time)

/-- The end region over the times `U` given by the charts of the labels. -/
def region [T2Space S] (hJ : K ⊆ J.carrier) (hn : U.Nonempty) (ho : U.OrdConnected) :
    h.EndRegion U where
  nonempty := hn
  interval := ho
  core := core h P U φ
  within _ hp := hp.1
  closed := core_closed h P C hK
  compact _ hB _ hc := core_compact h P C hK hJ hB hc
  homeo := outer h P C hK
  clock _ := rfl

end Curvature.Showcase.Ends
