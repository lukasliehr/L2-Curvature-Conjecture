import Curvature.Bel.Cuts.Data.Basic
import Curvature.Bel.Cuts.Widths

/-!
# Eventual localization on compact sets

Lemma 19.31 (`st:fd021-1:localization`). A single compactness argument
works for every subfamily of the inequalities and also with a fixed
closed condition on the compact set.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Bel.Cuts

variable {X ι : Type*} [MetricSpace X] {K U W : Set X}
    {f : ι → X → ℝ} {w : ι → ℕ → ℝ}

theorem localization (hk : IsCompact K) (hu : K ⊆ U) (hf : ∀ i, ContinuousOn (f i) U)
    (hw : ∀ i, Tendsto (w i) atTop (𝓝 0)) {S : Set ι} (ho : IsOpen W)
    (hs : {x ∈ K | ∀ i ∈ S, 0 ≤ f i x} ⊆ W) :
    ∀ᶠ m in atTop, {x ∈ K | ∀ i ∈ S, -w i m ≤ f i x} ⊆ W := by
  by_contra h
  obtain ⟨a,ha,he⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  simp only [Set.not_subset,mem_setOf_eq] at he
  choose x hx hv using he
  obtain ⟨p,hp,b,hb,ht⟩ := hk.tendsto_subseq (x := x) (fun m => (hx m).1)
  have hc : p ∈ Wᶜ := ho.isClosed_compl.mem_of_tendsto ht (.of_forall fun m => hv (b m))
  apply hc
  apply hs
  refine ⟨hp,fun i hi => ?_⟩
  have hf' := ((hf i).mono hu).continuousWithinAt hp
  have hh := hf'.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun m => (hx (b m)).1⟩)
  have hd := ((hw i).comp (ha.tendsto_atTop.comp hb.tendsto_atTop)).neg
  rw [neg_zero] at hd
  exact le_of_tendsto_of_tendsto hd hh (.of_forall fun m => (hx (b m)).2 i hi)

theorem compact_inter_test (hk : IsCompact K) (hU : IsOpen U) (hu : K ⊆ U)
    {g : X → ℝ} (hg : ContinuousOn g U) {T : Set ℝ} (ht : IsClosed T) :
    IsCompact (K ∩ g ⁻¹' T) := by
  have he : K ∩ g ⁻¹' T = K ∩ (U ∩ g ⁻¹' Tᶜ)ᶜ := by
    ext x
    exact and_congr_right fun hx => by simp [hu hx]
  rw [he]
  exact hk.inter_right (hg.isOpen_inter_preimage hU ht.isOpen_compl).isClosed_compl

theorem localization_strip (hU : IsOpen U) (hk : IsCompact K) (hu : K ⊆ U) (hf : ∀ i, ContinuousOn (f i) U)
    (hw : ∀ i, Tendsto (w i) atTop (𝓝 0)) (i : ι) (ho : IsOpen W)
    (hs : {x ∈ K | f i x = 0} ⊆ W) :
    ∀ᶠ m in atTop, {x ∈ K | -w i m ≤ f i x ∧ f i x ≤ 0} ⊆ W := by
  have hc : IsCompact (K ∩ f i ⁻¹' Iic 0) :=
    compact_inter_test hk hU hu (hf i) isClosed_Iic
  have hh := localization hc (inter_subset_left.trans hu) hf hw (S := {i}) ho
    (fun x hx => hs ⟨hx.1.1,le_antisymm hx.1.2 (hx.2 i rfl)⟩)
  filter_upwards [hh] with m hm
  intro x hx
  exact hm ⟨⟨hx.1,hx.2.2⟩,fun j hj => by rw [show j = i from hj]; exact hx.2.1⟩

end Curvature.Bel.Cuts
