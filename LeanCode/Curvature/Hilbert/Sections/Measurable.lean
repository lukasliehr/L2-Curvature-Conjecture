import Curvature.Hilbert.Sections.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurability in bundle trivializations

Definition `st:fd006-1:bundle-data`. On each base set, use the restriction
of the given measurable structure. For the frame itself both coordinate
maps are jointly Borel, independently of this choice.
-/

open Filter MeasureTheory Set Bundle FiberBundle TopologicalSpace
open scoped Bundle
noncomputable section

namespace Curvature.Hilbert.Sections

theorem measurable_cover {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable ι] {f : α → β} (W : ι → Set α) (hW : ∀ i, MeasurableSet (W i))
    (hc : ∀ x, ∃ i, x ∈ W i) (h : ∀ i, Measurable ((W i).restrict f)) :
    Measurable f := by
  intro t ht
  have he : f ⁻¹' t = ⋃ i, Subtype.val '' ((W i).restrict f ⁻¹' t) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := hc x
      exact mem_iUnion.mpr ⟨i,⟨x,hi⟩,hx,rfl⟩
    · intro hx
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (MeasurableEmbedding.subtype_coe (hW i)).measurableSet_image.mpr (h i ht)

theorem borel_of_pieces {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Countable ι] {f : α → β} (W : ι → Set α) (hW : ∀ i, MeasurableSet[borel α] (W i))
    (hc : ∀ x, ∃ i, x ∈ W i) (h : ∀ i, ContinuousOn f (W i)) :
    @Measurable α β (borel α) (borel β) f := by
  letI : MeasurableSpace α := borel α
  letI : BorelSpace α := ⟨rfl⟩
  letI : MeasurableSpace β := borel β
  letI : BorelSpace β := ⟨rfl⟩
  exact measurable_cover W hW hc fun i => (h i).restrict.measurable

private theorem borel_comp {α β γ : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {f : α → β} {g : β → γ} {S : Set β}
    (hg : ContinuousOn g S) (hf : @Measurable α β inferInstance (borel β) f)
    (hs : ∀ x, f x ∈ S) : @Measurable α γ inferInstance (borel γ) (g ∘ f) := by
  letI : MeasurableSpace β := borel β
  letI : BorelSpace β := ⟨rfl⟩
  letI : MeasurableSpace γ := borel γ
  letI : BorelSpace γ := ⟨rfl⟩
  exact hg.restrict.measurable.comp (hf.subtype_mk (h := hs))

variable {M F : Type*} [TopologicalSpace M] [TopologicalSpace F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] {m : ℕ}

section Sections

variable [MeasurableSpace M] {s : ∀ x, V x}

/-- Coordinates of a measurable section, even for an arbitrary continuous
trivialization. In particular this gives the smooth charts of the atlas. -/
theorem MeasurableSection.coordinates (hs : MeasurableSection F s)
    (e : Trivialization F (π F V)) :
    @Measurable e.baseSet F inferInstance (borel F)
      (fun x => (e (TotalSpace.mk' F x.val (s x.val))).2) := by
  unfold MeasurableSection at hs
  exact borel_comp (g := fun w => (e w).2) e.continuousOn.snd (hs.comp (measurable_subtype_coe (p := (· ∈ e.baseSet))))
    (fun x => e.mem_source.mpr x.property)

omit [TopologicalSpace F] in
theorem of_continuous [OpensMeasurableSpace M]
    (hs : Continuous (fun x => TotalSpace.mk' F x (s x))) : MeasurableSection F s :=
  hs.borel_measurable.mono OpensMeasurableSpace.borel_le le_rfl

variable [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [SecondCountableTopology M]
    [OpensMeasurableSpace M]

theorem measurableSection_iff (s : ∀ x, V x) :
    MeasurableSection F s ↔
      ∀ e : Trivialization F (π F V), MemTrivializationAtlas e →
        @Measurable e.baseSet F inferInstance (borel F)
          (fun x => (e (TotalSpace.mk' F x.val (s x.val))).2) := by
  refine ⟨fun h e _ => h.coordinates e,fun h => ?_⟩
  let W (x : M) := (trivializationAt F V x).baseSet
  obtain ⟨J,hJ,hcover⟩ := isOpen_iUnion_countable W
    (fun x => (trivializationAt F V x).open_baseSet)
  letI : Countable J := hJ.to_subtype
  have hc (x : M) : ∃ i : J, x ∈ W i.val := by
    have hh : x ∈ ⋃ i ∈ J, W i := by
      rw [hcover]
      exact mem_iUnion.mpr ⟨x,mem_baseSet_trivializationAt F V x⟩
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hh
    exact ⟨⟨i,hi⟩,hx⟩
  unfold MeasurableSection
  letI : MeasurableSpace (TotalSpace F V) := borel _
  refine measurable_cover (fun i : J => W i.val) (fun i =>
    (trivializationAt F V i.val).open_baseSet.measurableSet) hc ?_
  intro i
  let e := trivializationAt F V i.val
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  let c (x : e.baseSet) := (e (TotalSpace.mk' F x.val (s x.val))).2
  have hm : Measurable c := h e inferInstance
  have ht : @Measurable e.baseSet (M × F) inferInstance (borel _)
      (fun x => (x.val,c x)) :=
    (measurable_subtype_coe.prodMk hm).mono le_rfl OpensMeasurableSpace.borel_le
  have hf := borel_comp e.toOpenPartialHomeomorph.continuousOn_symm ht
    (fun x => e.mem_target.mpr x.property)
  have he : e.toOpenPartialHomeomorph.symm ∘ (fun x : e.baseSet => (x.val,c x)) =
      (W i.val).restrict (fun x => TotalSpace.mk' F x (s x)) :=
    funext fun x => e.symm_apply_mk_proj (x := TotalSpace.mk' F x.val (s x.val))
      (e.mem_source.mpr x.property)
  rwa [he] at hf

end Sections

namespace Frame

variable [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    (U : Frame F V m) (e : Trivialization F (π F V))

theorem forward_local :
    @Measurable (e.baseSet × F) (Model m) (borel _) inferInstance
      (fun z => U.iso z.1.val (e.symm z.1.val z.2)) := by
  have hc : Continuous (fun z : e.baseSet × F =>
      TotalSpace.mk' F z.1.val (e.symm z.1.val z.2)) :=
    e.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property,trivial⟩)
  exact U.forward.comp hc.borel_measurable

theorem inverse_local :
    @Measurable (e.baseSet × Model m) F (borel _) (borel _)
      (fun z => (e (TotalSpace.mk' F z.1.val ((U.iso z.1.val).symm z.2))).2) := by
  letI : MeasurableSpace (e.baseSet × Model m) := borel _
  have h : Continuous (fun z : e.baseSet × Model m => (z.1.val,z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact borel_comp (g := fun w => (e w).2) e.continuousOn.snd (U.inverse.comp h.borel_measurable)
    (fun z => e.mem_source.mpr z.1.property)

end Frame
end Curvature.Hilbert.Sections
