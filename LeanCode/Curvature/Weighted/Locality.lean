import Curvature.Weighted.WeakCalculus.Classical
import Curvature.Weighted.Locality.Transition
import Curvature.Weighted.Locality.Tests

/-!
# Sobolev locality and zero extension

Lemma 16.11 (`st:fd016-1:weak-locality`). Countability is used to
select one derivative representative. On every member of the
original cover it agrees almost everywhere with the local derivative.
This applies to arbitrary open sets, including the empty set.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Weighted

open Sobolev (HasWeakPartial HasWeakDeriv coordinateDirections)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Region} {f : X → E} {s : ℕ}

namespace LocalSobolev
variable {ι : Type*} (U : ι → Region) (hc : (Ω : Set X) ⊆ ⋃ i, (U i : Set X))
    (h : ∀ i, LocalSobolev (U i) s f)

include hc h

theorem of_cover : LocalSobolev Ω s f := by
  classical
  refine ⟨Locality.local_two U hc fun i => (h i).localL2,fun α => ?_⟩
  obtain ⟨J,hJ,hcover⟩ := isOpen_iUnion_countable (fun i => (U i : Set X)) fun i => (U i).isOpen
  letI : Countable J := hJ.to_subtype
  have hex (x : X) (hx : x ∈ Ω) : ∃ i : J, x ∈ U i.val := by
    have hm : x ∈ ⋃ i ∈ J, (U i : Set X) := hcover.symm ▸ (hc hx)
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp hm
    exact ⟨⟨i,hi⟩,hu⟩
  let d (i : ι) := derivative (U i) α.val f
  let g (x : X) := if hx : x ∈ Ω then d (hex x hx).choose.val x else 0
  let V (i : ι) := Ω ⊓ U i
  have cover : (Ω : Set X) ⊆ ⋃ i, (V i : Set X) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  have agree (i : ι) : d i =ᵐ[vol (V i)] g := by
    have he (j : J) : ∀ᵐ x ∂(volume : Measure X), x ∈ (U i ⊓ U j.val : Region) → d i x = d j.val x :=
      (ae_restrict_iff' (U i ⊓ U j.val).isOpen.measurableSet).mp
        ((HasWeakDeriv.restrict ((h i).weak α) inf_le_left).unique
          (HasWeakDeriv.restrict ((h j.val).weak α) inf_le_right))
    refine (ae_restrict_iff' (V i).isOpen.measurableSet).mpr ?_
    filter_upwards [ae_all_iff.mpr he] with x hx hx'
    dsimp only [g]
    rw [dif_pos (show x ∈ Ω from hx'.1)]
    exact hx _ ⟨hx'.2,(hex x hx'.1).choose_spec⟩
  have ht (i : ι) : LocalL2 (V i) (d i) :=
    fun K hK => (h i).derivative_local α K (hK.trans inter_subset_right)
  refine ⟨g,Locality.local_two V cover (fun i => (ht i).congr (agree i)),?_⟩
  exact Locality.weak V cover (coordinateDirections α.val) (fun i =>
    (HasWeakDeriv.restrict ((h i).weak α) inf_le_right).congr EventuallyEq.rfl (agree i))

theorem cover_derivative (hu : ∀ i, U i ≤ Ω) (i : ι) {α : Index} (hα : degree α ≤ s) :
    derivative Ω α f =ᵐ[vol (U i)] derivative (U i) α f :=
  ((of_cover U hc h).derivative_restrict (hu i) hα).symm

omit hc h in
theorem of_local (h : ∀ x ∈ Ω, ∃ U : Region, x ∈ U ∧ U ≤ Ω ∧ LocalSobolev U s f) :
    LocalSobolev Ω s f := by
  choose U hu _ hh using fun x : Ω => h x.val x.property
  exact of_cover U (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩) hh

end LocalSobolev

namespace LocalSobolev

variable {F : Set X} (hf : LocalSobolev Ω s f) (hF : IsClosed F) (hs : F ⊆ Ω)
    (hz : f =ᵐ[volume.restrict ((Ω : Set X) \ F)] 0)

include hf hF hs hz

theorem extend_closed : LocalSobolev ⊤ s ((Ω : Set X).indicator f) := by
  let V : Region := ⟨Fᶜ,hF.isOpen_compl⟩
  refine of_local fun x _ => ?_
  by_cases hx : x ∈ Ω
  · exact ⟨Ω,hx,le_top,hf.congr ((ae_restrict_mem Ω.isOpen.measurableSet).mono
      fun _ hy => (indicator_of_mem hy f).symm)⟩
  · refine ⟨V,fun hm => hx (hs hm),le_top,?_⟩
    have he : (0 : X → E) =ᵐ[vol V] (Ω : Set X).indicator f := by
      have hh := (ae_restrict_iff' (Ω.isOpen.measurableSet.diff hF.measurableSet)).mp hz
      filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem V.isOpen.measurableSet] with y hy hv
      by_cases hm : y ∈ Ω
      · rw [indicator_of_mem hm]
        exact (hy ⟨hm,hv⟩).symm
      · exact (indicator_of_notMem hm f).symm
    exact (classical_localSobolev (show ContDiffOn ℝ s (0 : X → E) V from contDiffOn_const)).congr he

theorem derivative_extend_closed {α : Index} (hα : degree α ≤ s) :
    derivative ⊤ α ((Ω : Set X).indicator f) =ᵐ[volume] (Ω : Set X).indicator (derivative Ω α f) := by
  have hu := hf.extend_closed hF hs hz
  have he : (Ω : Set X).indicator f =ᵐ[vol Ω] f :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hm => indicator_of_mem hm _
  have hi := HasWeakDeriv.eq_of_source
    (HasWeakDeriv.restrict (hu.partial hα) (le_top : Ω ≤ ⊤)) (hf.partial hα) he
  let V : Region := ⟨Fᶜ,hF.isOpen_compl⟩
  have hz' : (Ω : Set X).indicator f =ᵐ[vol V] 0 := by
    have hh := (ae_restrict_iff' (Ω.isOpen.measurableSet.diff hF.measurableSet)).mp hz
    filter_upwards [ae_restrict_of_ae hh,ae_restrict_mem V.isOpen.measurableSet] with y hy hv
    by_cases hm : y ∈ Ω
    · rw [indicator_of_mem hm]
      exact hy ⟨hm,hv⟩
    · exact indicator_of_notMem hm _
  have ho := hu.vanish (le_top : V ≤ ⊤) hz' hα
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hi,
    (ae_restrict_iff' V.isOpen.measurableSet).mp ho] with x hx hy
  by_cases hm : x ∈ Ω
  · rw [indicator_of_mem hm]
    exact hx hm
  · rw [indicator_of_notMem hm]
    exact hy (fun h => hm (hs h))

end LocalSobolev
end Curvature.Weighted
