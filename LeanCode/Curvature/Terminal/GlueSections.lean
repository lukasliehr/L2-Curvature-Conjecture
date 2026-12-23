import Curvature.Geometry.TimeCut.Composition
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Gluing smooth sections on relatively open sets

Part 19, `st:xb-198:glue-sections`. Smoothness of a map on a manifold with
boundary is the convention C1 of `st:coarea:conventions`: a smooth extension to
an open set of the model space in every pair of charts, together with the
manifold smoothness of mathlib. The glued map has near each point the
representative of any member containing it. Only the transitions of the base
enter, since the chart of the union may be centred outside that member.
-/

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.GlueSections

variable {E F H K M B A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [TopologicalSpace B] [ChartedSpace H M] [ChartedSpace K B]
    {π : B → M}

/-- A smooth section of the projection `π` over an open subset, up to the boundary. -/
structure IsSection (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K) (π : B → M)
    (U : Opens M) (s : U → B) : Prop where
  projects : ∀ x, π (s x) = x.val
  smooth : ContMDiff I J ∞ s
  extends_charts : HasChartExtensions I J s

theorem mem_source {U : Opens M} {a x : U} :
    x ∈ (extChartAt I a).source ↔ x.val ∈ (extChartAt I a.val).source := by
  rw [extChartAt_source,Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_source,
    extChartAt_source]
  rfl

/-- The smooth map condition only depends on the germ of a map on open subsets,
also when the chart centre lies outside the smaller set. -/
theorem representative (ha : HasChartExtensions I I (id : M → M)) {U V : Opens M} {s : U → B}
    {t : V → B} (hs : HasChartExtensions I J s) {p a : V} {b : B} (hu : p.val ∈ U)
    (he : ∀ (x : M) (hx : x ∈ U) (hv : x ∈ V), t ⟨x,hv⟩ = s ⟨x,hx⟩)
    (hp : p ∈ (extChartAt I a).source) (hb : t p ∈ (extChartAt J b).source) :
    ∃ (f : E → F) (W : Set E), ChartRepresentative I J t a b p f W := by
  let q : U := ⟨p.val,hu⟩
  have hq : t p = s q := he p.val hu p.2
  have hpa := (mem_source (I := I)).mp hp
  obtain ⟨φ,O,D⟩ := ha p.val a.val p.val hpa (mem_extChartAt_source (I := I) p.val)
  obtain ⟨ψ,O',R⟩ := hs q q b (mem_extChartAt_source (I := I) q) (by rwa [← hq])
  obtain ⟨P,hP,hP'⟩ : ∃ P : Set E, IsOpen P ∧ (extChartAt I a.val).target ∩ P =
      (extChartAt I a.val).target ∩ (extChartAt I a.val).symm ⁻¹' (U : Set M) := by
    obtain ⟨P,hP,h⟩ :=
      (continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := I) a.val)) _ U.isOpen
    exact ⟨P,hP,by rw [inter_comm,← h,inter_comm]⟩
  have hinU (x : V) (hx : x ∈ (extChartAt I a).source) (hxP : extChartAt I a x ∈ P) :
      x.val ∈ U := by
    have hx' := (mem_source (I := I)).mp hx
    have h : extChartAt I a.val x.val ∈ (extChartAt I a.val).target ∩
        (extChartAt I a.val).symm ⁻¹' (U : Set M) := by
      rw [← hP']
      exact ⟨(extChartAt I a.val).map_source hx',hxP⟩
    have h' := h.2
    rwa [mem_preimage,(extChartAt I a.val).left_inv hx'] at h'
  have hmem : extChartAt I a.val p.val ∈ P := by
    have h : extChartAt I a.val p.val ∈ (extChartAt I a.val).target ∩ P := by
      rw [hP']
      refine ⟨(extChartAt I a.val).map_source hpa,?_⟩
      rwa [mem_preimage,(extChartAt I a.val).left_inv hpa]
    exact h.2
  have key (x : V) (hx : x ∈ (extChartAt I a).source)
      (hw : extChartAt I a x ∈ (O ∩ φ ⁻¹' O') ∩ P) :
      ∃ hxU : x.val ∈ U, (⟨x.val,hxU⟩ : U) ∈ (extChartAt I q).source ∧
        φ (extChartAt I a x) = extChartAt I q ⟨x.val,hxU⟩ := by
    refine ⟨hinU x hx hw.2,?_,?_⟩
    · exact (mem_source (I := I)).mpr (D.mapsTo x.val ((mem_source (I := I)).mp hx) hw.1.1)
    · exact D.agrees x.val ((mem_source (I := I)).mp hx) hw.1.1
  refine ⟨ψ ∘ φ,(O ∩ φ ⁻¹' O') ∩ P,
    (D.smooth.continuousOn.isOpen_inter_preimage D.isOpen R.isOpen).inter hP,
    ⟨⟨D.mem,?_⟩,hmem⟩,
    (R.smooth.comp (D.smooth.mono inter_subset_left) inter_subset_right).mono inter_subset_left,
    fun x hx hw => ?_,fun x hx hw => ?_⟩
  · have h := D.agrees p.val hpa D.mem
    change φ (extChartAt I a.val p.val) ∈ O'
    rw [h]
    exact R.mem
  · obtain ⟨hxU,hs',hφ⟩ := key x hx hw
    have h := R.mapsTo ⟨x.val,hxU⟩ hs' (by rw [← hφ]; exact hw.1.2)
    rwa [← he x.val hxU x.2] at h
  · obtain ⟨hxU,hs',hφ⟩ := key x hx hw
    have h := R.agrees ⟨x.val,hxU⟩ hs' (by rw [← hφ]; exact hw.1.2)
    rw [Function.comp_apply,hφ,h,← he x.val hxU x.2]

/-- A map that agrees near each point with a smooth map of an open set is smooth. -/
theorem smooth_of_members {V : Opens M} {t : V → B}
    (h : ∀ p : V, ∃ (U : Opens M) (s : U → B), p.val ∈ U ∧ ContMDiff I J ∞ s ∧
      ∀ (x : M) (hx : x ∈ U) (hv : x ∈ V), t ⟨x,hv⟩ = s ⟨x,hx⟩) : ContMDiff I J ∞ t := by
  intro p
  obtain ⟨U,s,hp,hs,he⟩ := h p
  have hW : (U ⊓ V : Opens M) ≤ V := inf_le_right
  have hW' : (U ⊓ V : Opens M) ≤ U := inf_le_left
  have hi := (hs.comp (contMDiff_inclusion (I := I) (n := ∞) hW')) ⟨p.val,hp,p.2⟩
  have hc : t ∘ Opens.inclusion hW = s ∘ Opens.inclusion hW' := by
    funext x
    exact he x.val (hW' x.2) (hW x.2)
  rw [← hc] at hi
  exact ((contDiffWithinAt_localInvariantProp (I := I) (I' := J) ∞).liftPropAt_iff_comp_inclusion hW
    t ⟨p.val,hp,p.2⟩).mpr hi

/-- Consistent smooth sections on a family of relatively open sets have a
unique common extension to the union, and it is smooth up to the boundary. -/
theorem glue (ha : HasChartExtensions I I (id : M → M)) (U : A → Opens M)
    (s : ∀ i, U i → B) (hs : ∀ i, IsSection I J π (U i) (s i))
    (h : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), s i ⟨x,hi⟩ = s j ⟨x,hj⟩) :
    ∃! t : (⨆ i, U i : Opens M) → B, IsSection I J π (⨆ i, U i) t ∧
      ∀ i x (hx : x ∈ U i), t ⟨x,Opens.mem_iSup.mpr ⟨i,hx⟩⟩ = s i ⟨x,hx⟩ := by
  let c (x : (⨆ i, U i : Opens M)) : A := (Opens.mem_iSup.mp x.2).choose
  have hc (x) : x.val ∈ U (c x) := (Opens.mem_iSup.mp x.2).choose_spec
  let t (x : (⨆ i, U i : Opens M)) : B := s (c x) ⟨x.val,hc x⟩
  have ht (i x) (hx : x ∈ U i) (hv : x ∈ (⨆ i, U i : Opens M)) : t ⟨x,hv⟩ = s i ⟨x,hx⟩ :=
    h _ _ _ _ _
  refine ⟨t,⟨⟨fun x => (hs (c x)).projects _,?_,?_⟩,fun i x hx => ht i x hx _⟩,?_⟩
  · exact smooth_of_members fun p => ⟨U (c p),s (c p),hc p,(hs _).smooth,ht (c p)⟩
  · intro p a b hp hb
    exact representative ha (hs (c p)).extends_charts (hc p) (ht (c p)) hp hb
  · rintro t' ⟨_,ht'⟩
    funext x
    exact ht' (c x) x.val (hc x)

end Curvature.Terminal.GlueSections
