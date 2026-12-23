import Curvature.Terminal.Collar.Labels
import Curvature.Weighted.Identification

/-!
# Transfer of an end atlas in the labels

For `st:fd198-1:attach-collar`, step 4. Two spacetimes have the same labels, and over two windows
of times, translated by `σ`, their leaves have the same forms in the labels. The part of one
spacetime over its window is homeomorphic to the part of the other one. An end atlas of the first
spacetime over its window defines one of the second, with the same arrays on the exterior.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Collar

open Harmonic (X)
open Temporal (Leaf Parametrization Space inclusion)
open Temporal.Space (EndAtlas EndRegion)
open Weighted (exterior vol)

local notation "S₃" => 𝓘(ℝ,X)

variable {E H M E' H' M' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M'] [ChartedSpace H' M'] [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {g : BilinearField I M} {f : BilinearField I' M'} {J K : Time.Domain}
    {t : M → ℝ} {u : M' → ℝ} {F : ℝ × N → M} {G : ℝ × N → M'}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : K, ChartedSpace X (Leaf K u s)]

theorem time_homeo (h : Space I g J t) (P : Parametrization I g J t F) (z : J × N) :
    h.time (P.homeo z) = z.1 := Subtype.ext (P.level _ z.1.property _)

theorem homeo_symm (h : Space I g J t) (P : Parametrization I g J t F) (p : M) :
    P.homeo.symm p = (h.time p,P.label p) := Prod.ext (Subtype.ext (P.fst_inverse p)) rfl

theorem strip_mem (h : Space I g J t) (P : Parametrization I g J t F) {U : Set J} (z : U × N) :
    P.homeo (z.1.val,z.2) ∈ h.time ⁻¹' U := by
  rw [mem_preimage,time_homeo]
  exact z.1.property

/-- The part of a spacetime over a set of times in the labels. -/
def strip (h : Space I g J t) (P : Parametrization I g J t F) (U : Set J) :
    ↥(h.time ⁻¹' U) ≃ₜ U × N where
  toFun p := (⟨h.time p.val,p.property⟩,P.label p.val)
  invFun z := ⟨P.homeo (z.1.val,z.2),strip_mem h P z⟩
  left_inv p := Subtype.ext ((congrArg P.homeo (homeo_symm h P p.val).symm).trans
    (P.homeo.apply_symm_apply p.val))
  right_inv z := Prod.ext (Subtype.ext (time_homeo h P (z.1.val,z.2))) (P.label_map z.1.val z.2)
  continuous_toFun := ((h.continuous_time.comp continuous_subtype_val).subtype_mk _).prodMk
    (P.homeo.symm.continuous.snd.comp continuous_subtype_val)
  continuous_invFun := (P.homeo.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

theorem leaf_mem (h : Space I g J t) {U : Set J} (s : U) (p : Leaf J t s.val) :
    h.time p.val ∈ U := (h.time_leaf s.val p).symm ▸ s.property

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] {h : Space I g J t} {P : Parametrization I g J t F}
    {k : Space I' f K u} {Q : Parametrization I' f K u G} {σ : ℝ} {U : Set J} {V : Set K}

/-- Two windows of times which correspond by the translation by `σ`, over which the leaves have
the same forms in the labels. -/
structure Shifted (h : Space I g J t) (P : Parametrization I g J t F) (k : Space I' f K u)
    (Q : Parametrization I' f K u G) (σ : ℝ) (U : Set J) (V : Set K) : Prop where
  into : ∀ v ∈ V, ∃ r ∈ U, r.val = v.val-σ
  onto : ∀ r ∈ U, ∃ v ∈ V, v.val = r.val+σ
  metric : ∀ v ∈ V, Q.metric v.val = P.metric (v.val-σ)
  second : ∀ v ∈ V, Q.second k v.val = P.second h (v.val-σ)

namespace Shifted

variable (W : Shifted h P k Q σ U V)
include W

theorem into_mem (v : V) : ∃ hr : v.val.val-σ ∈ J.carrier, (⟨v.val.val-σ,hr⟩ : J) ∈ U := by
  obtain ⟨r,hr,he⟩ := W.into v.val v.property
  have hm : v.val.val-σ ∈ J.carrier := he ▸ r.property
  exact ⟨hm,(Subtype.ext he : r = ⟨_,hm⟩) ▸ hr⟩

theorem onto_mem (r : U) : ∃ hv : r.val.val+σ ∈ K.carrier, (⟨r.val.val+σ,hv⟩ : K) ∈ V := by
  obtain ⟨v,hv,he⟩ := W.onto r.val r.property
  have hm : r.val.val+σ ∈ K.carrier := he ▸ v.property
  exact ⟨hm,(Subtype.ext he : v = ⟨_,hm⟩) ▸ hv⟩

/-- The translation of the windows. -/
def index : V ≃ₜ U where
  toFun v := ⟨⟨v.val.val-σ,(W.into_mem v).choose⟩,(W.into_mem v).choose_spec⟩
  invFun r := ⟨⟨r.val.val+σ,(W.onto_mem r).choose⟩,(W.onto_mem r).choose_spec⟩
  left_inv v := Subtype.ext (Subtype.ext (sub_add_cancel v.val.val σ))
  right_inv r := Subtype.ext (Subtype.ext (add_sub_cancel_right r.val.val σ))
  continuous_toFun := (((continuous_subtype_val.comp continuous_subtype_val).sub
    continuous_const).subtype_mk _).subtype_mk _
  continuous_invFun := (((continuous_subtype_val.comp continuous_subtype_val).add
    continuous_const).subtype_mk _).subtype_mk _

theorem index_val (v : V) : (W.index v).val.val = v.val.val-σ := rfl

/-- The homeomorphism of the two parts. -/
def map : ↥(k.time ⁻¹' V) ≃ₜ ↥(h.time ⁻¹' U) :=
  (strip k Q V).trans ((W.index.prodCongr (.refl N)).trans (strip h P U).symm)

theorem map_val (q : ↥(k.time ⁻¹' V)) : (W.map q).val = F (u q.val-σ,Q.label q.val) := rfl

theorem map_time (q : ↥(k.time ⁻¹' V)) :
    h.time (W.map q).val = (W.index ⟨k.time q.val,q.property⟩).val :=
  Subtype.ext (P.level _ (W.index ⟨k.time q.val,q.property⟩).val.property _)

variable (R : h.EndRegion U)

/-- The core of the second spacetime. -/
def core : Set M' := Subtype.val '' (W.map ⁻¹' (Subtype.val ⁻¹' R.core))

theorem mem_core (q : ↥(k.time ⁻¹' V)) : q.val ∈ W.core R ↔ (W.map q).val ∈ R.core := by
  constructor
  · rintro ⟨q',hq,he⟩
    have he' : q' = q := Subtype.ext he
    rw [← he']
    exact hq
  · exact fun hq => ⟨q,hq,rfl⟩

/-- The homeomorphism of the exterior parts. -/
def outer : ↥((k.time ⁻¹' V) \ W.core R) ≃ₜ ↥((h.time ⁻¹' U) \ R.core) where
  toFun q := ⟨(W.map ⟨q.val,q.property.1⟩).val,(W.map ⟨q.val,q.property.1⟩).property,
    fun hc => q.property.2 ((W.mem_core R ⟨q.val,q.property.1⟩).mpr hc)⟩
  invFun p := ⟨(W.map.symm ⟨p.val,p.property.1⟩).val,
    (W.map.symm ⟨p.val,p.property.1⟩).property,fun hc => p.property.2 (by
      have he := (W.mem_core R _).mp hc
      rwa [W.map.apply_symm_apply] at he)⟩
  left_inv q := Subtype.ext (show (W.map.symm (W.map ⟨q.val,q.property.1⟩)).val = q.val by
    rw [W.map.symm_apply_apply])
  right_inv p := Subtype.ext (show (W.map (W.map.symm ⟨p.val,p.property.1⟩)).val = p.val by
    rw [W.map.apply_symm_apply])
  continuous_toFun := (continuous_subtype_val.comp
    (W.map.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    (W.map.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem outer_val (q : ↥((k.time ⁻¹' V) \ W.core R)) :
    (W.outer R q).val = (W.map ⟨q.val,q.property.1⟩).val := rfl

/-- Over a compact interval of times the core is compact. -/
theorem core_compact {B : Set K} (hb : B ⊆ V) (ho : B.OrdConnected) (hc : IsCompact B) :
    IsCompact (W.core R ∩ k.time ⁻¹' B) := by
  let B' : Set J := {r | ∃ v ∈ B, r.val = v.val-σ}
  have hsub : B' ⊆ U := by
    rintro r ⟨v,hv,he⟩
    obtain ⟨r',hr',he'⟩ := W.into v (hb hv)
    exact (Subtype.ext (he'.trans he.symm) : r' = r) ▸ hr'
  have hord : B'.OrdConnected := by
    refine ⟨fun r hr r' hr' x hx => ?_⟩
    obtain ⟨v,hv,he⟩ := hr
    obtain ⟨v',hv',he'⟩ := hr'
    have h₁ : r.val ≤ x.val := hx.1
    have h₂ : x.val ≤ r'.val := hx.2
    have h₃ : v.val ≤ x.val+σ := by linarith
    have h₄ : x.val+σ ≤ v'.val := by linarith
    have hx' : x.val+σ ∈ K.carrier := K.connected.out v.property v'.property ⟨h₃,h₄⟩
    exact ⟨⟨_,hx'⟩,ho.out hv hv' ⟨h₃,h₄⟩,(add_sub_cancel_right _ _).symm⟩
  have hB' : B' = Subtype.val '' (W.index '' ((Subtype.val : V → K) ⁻¹' B)) := by
    ext r
    constructor
    · rintro ⟨v,hv,he⟩
      exact ⟨W.index ⟨v,hb hv⟩,⟨⟨v,hb hv⟩,hv,rfl⟩,Subtype.ext he.symm⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨v.val,hv,rfl⟩
  have hcomp : IsCompact B' := by
    rw [hB']
    refine (IsCompact.image ?_ W.index.continuous).image continuous_subtype_val
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,Subtype.image_preimage_coe,
      inter_eq_right.mpr hb]
    exact hc
  have hcore := R.compact B' hsub hord hcomp
  have he : W.core R ∩ k.time ⁻¹' B = Subtype.val ''
      (W.map ⁻¹' ((Subtype.val : ↥(h.time ⁻¹' U) → M) ⁻¹' (R.core ∩ h.time ⁻¹' B'))) := by
    ext z
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,hz⟩
      refine ⟨q,⟨hq,k.time q.val,hz,?_⟩,rfl⟩
      rw [W.map_time]
      rfl
    · rintro ⟨q,⟨hq,v,hv,he⟩,rfl⟩
      refine ⟨⟨q,hq,rfl⟩,?_⟩
      rw [W.map_time] at he
      have he' : (k.time q.val).val = v.val := sub_left_injective he
      rw [mem_preimage,(Subtype.ext he' : k.time q.val = v)]
      exact hv
  rw [he]
  refine IsCompact.image (W.map.isCompact_preimage.mpr ?_) continuous_subtype_val
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,Subtype.image_preimage_coe,
    inter_eq_right.mpr (inter_subset_left.trans R.within)]
  exact hcore

/-- The end region of the second spacetime. -/
def region (hV : V.OrdConnected) : k.EndRegion V where
  nonempty := by
    obtain ⟨r,hr⟩ := R.nonempty
    obtain ⟨v,hv,-⟩ := W.onto r hr
    exact ⟨v,hv⟩
  interval := hV
  core := W.core R
  within := by
    rintro _ ⟨q,-,rfl⟩
    exact q.property
  closed := by
    rw [core,preimage_image_eq _ Subtype.val_injective]
    exact R.closed.preimage W.map.continuous
  compact _ hb ho hc := W.core_compact R hb ho hc
  homeo := (W.outer R).trans (R.homeo.trans (W.index.symm.prodCongr (.refl _)))
  clock q := by
    have he : (R.homeo (W.outer R q)).1 = W.index ⟨k.time q.val,q.property.1⟩ :=
      Subtype.ext ((R.clock _).trans (W.map_time ⟨q.val,q.property.1⟩))
    change (W.index.symm (R.homeo (W.outer R q)).1).val = _
    rw [he,W.index.symm_apply_apply]

variable [IsManifold S₃ ∞ N] [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)]
    [∀ s : K, IsManifold S₃ ∞ (Leaf K u s)]

/-- The leaves over the windows correspond by their labels. -/
def leaf (v : V) : Leaf K u v.val ≃ₘ^∞⟮S₃,S₃⟯ Leaf J t (W.index v).val :=
  leafMap h P k Q v.val (W.index v).val

theorem leaf_val (v : V) (p : Leaf K u v.val) :
    (W.leaf v p).val = (W.map ⟨p.val,leaf_mem k v p⟩).val := by
  refine (leafMap_val h P k Q v.val (W.index v).val p).trans ?_
  rw [W.map_val,W.index_val,p.property]

theorem leafCore_iff (hV : V.OrdConnected) (v : V) (p : Leaf K u v.val) :
    p ∈ (W.region R hV).leafCore v ↔ W.leaf v p ∈ R.leafCore (W.index v) := by
  change p.val ∈ W.core R ↔ (W.leaf v p).val ∈ R.core
  rw [W.leaf_val]
  exact W.mem_core R ⟨p.val,leaf_mem k v p⟩

theorem leaf_metric (v : V) :
    inducedField S₃ S₃ (W.leaf v) (inducedField S₃ I (inclusion J t (W.index v).val) g) =
      inducedField S₃ I' (inclusion K u v.val) f :=
  leafMap_metric (W.metric v.val v.property)

theorem leaf_second (v : V) :
    inducedField S₃ S₃ (W.leaf v) (h.spacelike (W.index v).val).k = (k.spacelike v.val).k :=
  leafMap_second (W.second v.val v.property)

variable (A : h.EndAtlas U) (hV : V.OrdConnected)

/-- The end atlas of the second spacetime. -/
def atlas : k.EndAtlas V where
  toEndRegion := W.region A.toEndRegion hV
  slice v := (A.slice (W.index v)).pull (W.leaf v)
  slice_core v := by
    change W.leaf v ⁻¹' (A.slice (W.index v)).core = _
    rw [A.slice_core]
    ext p
    exact (W.leafCore_iff A.toEndRegion hV v p).symm
  compatible v p := by
    have hp : W.leaf v p.val ∉ A.leafCore (W.index v) :=
      fun hc => p.property ((W.leafCore_iff A.toEndRegion hV v p.val).mpr hc)
    refine (A.compatible (W.index v) ⟨W.leaf v p.val,hp⟩).trans ?_
    exact congrArg (fun q => (A.phi q).val) (Subtype.ext (W.leaf_val v p.val))

variable {A}

/-- Both arrays agree on the exterior, so weighted continuity is preserved. -/
theorem weighted (w : A.WeightedContinuous) : (W.atlas A hV).WeightedContinuous := by
  have hm (v : V) :
      A.metricArray (W.index v) =ᵐ[vol (exterior 1)] (W.atlas A hV).metricArray v :=
    (ae_restrict_mem (exterior 1).isOpen.measurableSet).mono fun _ hx =>
      ((A.slice (W.index v)).pull_metricArray (W.leaf v) (W.leaf_metric v) hx).symm
  have hs (v : V) :
      A.secondArray (W.index v) =ᵐ[vol (exterior 1)] (W.atlas A hV).secondArray v :=
    (ae_restrict_mem (exterior 1).isOpen.measurableSet).mono fun _ hx =>
      ((A.slice (W.index v)).pull_array (W.leaf v) (W.leaf_second v) hx).symm
  refine ⟨fun v => (w.metric _).congr (hm v),fun v => (w.second _).congr (hs v),?_⟩
  apply (w.continuous.comp W.index.continuous).congr
  intro v
  exact Prod.ext ((Weighted.MemWeighted.toHs_eq_iff ℝ _ _).mpr (hm v))
    ((Weighted.MemWeighted.toHs_eq_iff ℝ _ _).mpr (hs v))

end Shifted

end Curvature.Terminal.Collar
