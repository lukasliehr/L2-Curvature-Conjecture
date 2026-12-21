import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Sort

/-!
# From ordered positions to blocks of labels

For `st:fm031-1:partition-derivatives`, a label is a member of
a finite set. Distinct labels may carry equal vectors. Enumerate
only the labels, independently of any directions attached to them.
-/

open Finset
noncomputable section

namespace Curvature.Optical.Partition

variable {ι : Type*} (I : Finset ι)

def label (j : Fin I.card) : ι := (I.equivFin.symm j).val

theorem label_mem (j : Fin I.card) : label I j ∈ I := (I.equivFin.symm j).property

theorem injective_label : Function.Injective (label I) :=
  Subtype.val_injective.comp I.equivFin.symm.injective

theorem mem_label (a : ι) : a ∈ I ↔ ∃ j, label I j = a := by
  constructor
  · intro ha
    exact ⟨I.equivFin ⟨a,ha⟩,congrArg Subtype.val (I.equivFin.symm_apply_apply ⟨a,ha⟩)⟩
  · rintro ⟨j,rfl⟩
    exact label_mem I _

variable [DecidableEq ι] (π : OrderedFinpartition I.card)

def block (i : Fin π.length) : Finset ι :=
  univ.image (label I ∘ π.emb i)

theorem mem_block (a : ι) (i : Fin π.length) :
    a ∈ block I π i ↔ ∃ j, label I (π.emb i j) = a := by
  simp [block,Function.comp_def]

theorem label_mem_block (i : Fin π.length) (j : Fin (π.partSize i)) :
    label I (π.emb i j) ∈ block I π i :=
  (mem_block I π _ i).mpr ⟨j,rfl⟩

theorem block_subset (i : Fin π.length) : block I π i ⊆ I := by
  intro a ha
  obtain ⟨j,rfl⟩ := (mem_block I π a i).mp ha
  exact label_mem I _

theorem block_nonempty (i : Fin π.length) : (block I π i).Nonempty :=
  ⟨_,label_mem_block I π i ⟨0,π.partSize_pos i⟩⟩

theorem same_block {i j : Fin π.length} {a : ι} (hi : a ∈ block I π i)
    (hj : a ∈ block I π j) : i = j := by
  obtain ⟨u,rfl⟩ := (mem_block I π a i).mp hi
  obtain ⟨v,hv⟩ := (mem_block I π _ j).mp hj
  exact by_contra fun hn => π.emb_ne_emb_of_ne hn ((injective_label I hv).symm)

theorem injective_block : Function.Injective (block I π) := by
  intro i j he
  obtain ⟨a,ha⟩ := block_nonempty I π i
  exact same_block I π ha (he ▸ ha)

def forget : Finpartition I :=
  Finpartition.ofExistsUnique (univ.image (block I π))
    (by
      intro B hB
      obtain ⟨i,_,rfl⟩ := mem_image.mp hB
      exact block_subset I π i)
    (by
      intro a ha
      obtain ⟨j,rfl⟩ := (mem_label I a).mp ha
      obtain ⟨i,hj⟩ := π.cover j
      obtain ⟨k,rfl⟩ := hj
      have hm := label_mem_block I π i k
      refine ⟨block I π i,⟨mem_image_of_mem _ (mem_univ _),hm⟩,?_⟩
      rintro B ⟨hb,hB⟩
      obtain ⟨l,_,rfl⟩ := mem_image.mp hb
      exact congrArg _ (same_block I π hB hm))
    (by
      intro he
      obtain ⟨i,_,hi⟩ := mem_image.mp he
      exact (block_nonempty I π i).ne_empty hi)

theorem mem_parts (B : Finset ι) :
    B ∈ (forget I π).parts ↔ ∃ i, block I π i = B := by
  change B ∈ univ.image (block I π) ↔ _
  simp

theorem block_mem (i : Fin π.length) : block I π i ∈ (forget I π).parts :=
  (mem_parts I π _).mpr ⟨i,rfl⟩

theorem label_in (j : Fin I.card) (i : Fin π.length) :
    label I j ∈ block I π i ↔ j ∈ Set.range (π.emb i) := by
  rw [mem_block]
  exact exists_congr fun _ => (injective_label I).eq_iff

end Curvature.Optical.Partition
