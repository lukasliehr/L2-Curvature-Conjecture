import Curvature.Einstein.CapInjectivity
import Curvature.Registration.Background
import Curvature.Geometry.ChartInverse

/-!
# One inverse near a compact set

`st:fm034-2:compact-inverse`. The open sets in the manifold statement
are relative to their original spaces. Present the common inverse on
open subtypes so that an empty source does not require extending an
inverse function into an empty type.
-/

open Filter Set Manifold TopologicalSpace Metric
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K O : Set X} {f : X → Y}

theorem compact_injective (ho : IsOpen O) (hk : IsCompact K) (hs : K ⊆ O)
    (hf : ContinuousOn f O) (hi : InjOn f K)
    (hl : ∀ p ∈ K, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ InjOn f U) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧ InjOn f W := by
  obtain ⟨W,hw,hkw,hiw⟩ := hi.exists_isOpen_superset hk
    (fun p hp => hf.continuousAt (ho.mem_nhds (hs hp)))
    (fun p hp => by
      obtain ⟨U,hu,hp',hiu⟩ := hl p hp
      exact ⟨U,hu.mem_nhds hp',hiu⟩)
  exact ⟨W ∩ O,hw.inter ho,subset_inter hkw hs,inter_subset_right,hiw.mono inter_subset_left⟩

omit [T2Space Y] in
/-- A relative interval about the common first coordinate works also
for a singleton interval and for an empty spatial compact set. -/
theorem inverse_product {I : Set ℝ} {a : I} {L : Set Y}
    {f : X → I × Y} (hk : IsCompact K) (hf : ContinuousOn f K)
    (he : f '' K = {a} ×ˢ L) {W : Set (I × Y)} (ho : IsOpen W) (hs : f '' K ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧ (Subtype.val ⁻¹' Ioo (a.val-δ) (a.val+δ)) ×ˢ L ⊆ W := by
  have hc : IsCompact L := by
    have H := (hk.image_of_continuousOn hf).image continuous_snd
    rw [he,Set.snd_image_prod (singleton_nonempty a)] at H
    exact H
  rw [he] at hs
  obtain ⟨U,V,hu,_,ha,hv,h⟩ := generalized_tube_lemma isCompact_singleton hc ho hs
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hu a (ha (mem_singleton _))
  refine ⟨δ,hδ,(Set.prod_mono ?_ hv).trans h⟩
  intro t ht
  apply hd
  rw [mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
  change t.val ∈ Ioo (a.val-δ) (a.val+δ) at ht
  constructor <;> linarith [ht.1,ht.2]

end Topological

section Manifold

variable {E F B C M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [TopologicalSpace C]
    {I : ModelWithCorners ℝ E B} {J : ModelWithCorners ℝ F C}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace B M] [ChartedSpace C N]
    [T2Space N] {f : M → N} {O K : Set M}

private theorem common_open (ho : IsOpen O) (hk : IsCompact K) (hs : K ⊆ O)
    (hi : InjOn f K) (hl : ∀ p ∈ K, IsLocalDiffeomorphAt I J ∞ f p) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧ InjOn f W ∧
      (∀ x ∈ W, IsLocalDiffeomorphAt I J ∞ f x) ∧ IsOpen (f '' W) := by
  let G := {x | IsLocalDiffeomorphAt I J ∞ f x}
  have hg : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨e,hx,he⟩
    exact mem_of_superset (e.open_source.mem_nhds hx) fun y hy => ⟨e,hy,he⟩
  have hf : ContinuousOn f (O ∩ G) :=
    fun _ hx => (show IsLocalDiffeomorphAt I J ∞ f _ from hx.2).contMDiffAt.continuousAt.continuousWithinAt
  have hl' (x) (hx : x ∈ K) : ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U := by
    obtain ⟨e,hx',he⟩ := hl x hx
    exact ⟨e.source,e.open_source,hx',fun p hp q hq h =>
      e.toPartialEquiv.injOn hp hq ((he hp).symm.trans (h.trans (he hq)))⟩
  obtain ⟨W,hw,ha,hb,hc⟩ := compact_injective (ho.inter hg) hk
    (subset_inter hs (fun _ hx => hl _ hx)) hf hi hl'
  refine ⟨W,hw,ha,hb.trans inter_subset_left,hc,hb.trans inter_subset_right,?_⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have he : IsLocalDiffeomorphAt I J ∞ f x := (hb hx).2
  have hm := he.localInverse_contMDiffAt.continuousAt
  have hz : he.localInverse (f x) ∈ W := by
    rw [he.localInverse_left_inv he.localInverse_mem_target]
    exact hx
  filter_upwards [hm.preimage_mem_nhds (hw.mem_nhds hz),
    he.localInverse_eventuallyEq_right] with y hy hey
  exact ⟨_,hy,hey⟩

omit [T2Space N] in
private theorem agree_inverse {W : Set M} (hw : IsOpen W) (hi : InjOn f W)
    {x : M} (hx : x ∈ W) (hl : IsLocalDiffeomorphAt I J ∞ f x) :
    ∀ᶠ y in 𝓝 (f x), ∀ z ∈ W, f z = y → z = hl.localInverse y := by
  have hz : hl.localInverse (f x) ∈ W := by
    rw [hl.localInverse_left_inv hl.localInverse_mem_target]
    exact hx
  filter_upwards [hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hw.mem_nhds hz),
    hl.localInverse_eventuallyEq_right] with y hy hey
  exact fun z hzw he => hi hzw hy (he.trans hey.symm)

/-- Relative diffeomorphism onto the open image, including an empty
compact set in an empty ambient manifold. -/
theorem compact_diffeomorph (ho : IsOpen O) (hk : IsCompact K) (hs : K ⊆ O)
    (hi : InjOn f K) (hl : ∀ p ∈ K, IsLocalDiffeomorphAt I J ∞ f p) :
    ∃ (W : Opens M) (V : Opens N) (e : W ≃ₘ^∞⟮I,J⟯ V),
      K ⊆ W ∧ (W : Set M) ⊆ O ∧ f '' (W : Set M) = V ∧ ∀ x : W, (e x).val = f x := by
  obtain ⟨A,hoA,hkA,hAO,hiA,hd,hB⟩ := common_open ho hk hs hi hl
  let W : Opens M := ⟨A,hoA⟩
  let V : Opens N := ⟨f '' A,hB⟩
  let F : W → V := fun x => ⟨f x,mem_image_of_mem f x.property⟩
  have hb : Function.Bijective F := by
    refine ⟨fun x y h => Subtype.ext (hiA x.property y.property (congrArg Subtype.val h)),?_⟩
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let e := Equiv.ofBijective F hb
  have he : ContMDiff I J ∞ e := by
    apply (ContMDiff.subtypeVal_comp_iff V _).mp
    intro x
    exact (hd x x.property).contMDiffAt.comp x (contMDiff_subtype_val x)
  have he' : ContMDiff J I ∞ e.symm := by
    apply (ContMDiff.subtypeVal_comp_iff W _).mp
    intro y
    have hy (y : V) : f (e.symm y) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
    have h := hd (e.symm y) (e.symm y).property
    have hm := h.localInverse_contMDiffAt
    have ha := agree_inverse hoA hiA (e.symm y).property h
    rw [hy] at hm ha
    refine (hm.comp y (contMDiff_subtype_val y)).congr_of_eventuallyEq ?_
    exact ((continuous_subtype_val.tendsto y).eventually ha).mono fun z hz =>
      hz _ (e.symm z).property (hy z)
  exact ⟨W,V,⟨e,he,he'⟩,hkA,hAO,rfl,fun _ => rfl⟩

/-- A total inverse representative is available when the source has
a point, as in the Euclidean application. -/
theorem compact_partial [Nonempty M] (ho : IsOpen O) (hk : IsCompact K) (hs : K ⊆ O)
    (hi : InjOn f K) (hl : ∀ p ∈ K, IsLocalDiffeomorphAt I J ∞ f p) :
    ∃ e : OpenPartialHomeomorph M N, ⇑e = f ∧ K ⊆ e.source ∧ e.source ⊆ O ∧
      ContMDiffOn I J ∞ f e.source ∧ ContMDiffOn J I ∞ e.symm e.target := by
  obtain ⟨W,hw,ha,hb,hc,hd,hv⟩ := common_open ho hk hs hi hl
  let e := Set.InjOn.toPartialEquiv f W hc
  have h₁ : ContMDiffOn I J ∞ f W := fun x hx => (hd x hx).contMDiffAt.contMDiffWithinAt
  have h₂ : ContMDiffOn J I ∞ e.symm (f '' W) := by
    rintro _ ⟨x,hx,rfl⟩
    have h := hd x hx
    refine (h.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [agree_inverse hw hc hx h, hv.mem_nhds (mem_image_of_mem f hx)] with y hy hfy
    exact hy _ (e.map_target hfy) (e.right_inv hfy)
  exact ⟨{ toPartialEquiv := e, open_source := hw, open_target := hv,
           continuousOn_toFun := h₁.continuousOn, continuousOn_invFun := h₂.continuousOn },
    rfl,ha,hb,h₁,h₂⟩

end Manifold

theorem compact_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {K O : Set E} (ho : IsOpen O)
    (hk : IsCompact K) (hs : K ⊆ O) (hf : ContDiffOn ℝ ∞ f O)
    (hi : InjOn f K) (hd : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E E, ⇑e = f ∧ K ⊆ e.source ∧ e.source ⊆ O ∧
      ContDiffOn ℝ ∞ f e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hl (x) (hx : x ∈ K) : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x := by
    obtain ⟨e,he,hx',_,hc,hc'⟩ :=
      smoothLocalInverse_of_injective ho (hs hx) hf (by simp) (hd x hx)
    exact ⟨{__ := e,contMDiffOn_toFun := hc.contMDiffOn,contMDiffOn_invFun := hc'.contMDiffOn},
      hx', fun _ _ => congrFun he.symm _⟩
  obtain ⟨e,he,hk',hs',hc,hc'⟩ := compact_partial ho hk hs hi hl
  exact ⟨e,he,hk',hs',contMDiffOn_iff_contDiffOn.mp hc,contMDiffOn_iff_contDiffOn.mp hc'⟩

end Curvature.Registration
