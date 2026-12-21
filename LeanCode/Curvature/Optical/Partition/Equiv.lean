import Curvature.Optical.Partition.Ordering

/-!
# Every finite partition occurs exactly once

Choose the maximum position in each block. Those positions and
the points of each individual block are then enumerated by the
increasing bijection. The construction also works for an empty
set of labels, with no maxima to choose.
-/

open Finset
noncomputable section

namespace Curvature.Optical.Partition

variable {ι : Type*} [DecidableEq ι] (I : Finset ι) (P : Finpartition I)

def last (j : Fin I.card) := (positions I P j).max' ⟨j,own I P j⟩

theorem last_mem (j : Fin I.card) : last I P j ∈ positions I P j := max'_mem _ _

theorem same_positions {j k : Fin I.card} (hk : k ∈ positions I P j) :
    positions I P k = positions I P j := by
  have he := P.part_eq_of_mem (P.part_mem.mpr (label_mem I j))
    ((mem_positions I P j k).mp hk)
  ext a
  rw [mem_positions,mem_positions,he]

theorem same_last {j k : Fin I.card} (hk : k ∈ positions I P j) :
    last I P k = last I P j := by
  have hh {a b : Finset (Fin I.card)} (he : a = b) (ha : a.Nonempty) (hb : b.Nonempty) :
      a.max' ha = b.max' hb := by subst b; rfl
  exact hh (same_positions I P hk) _ _

theorem last_top (j : Fin I.card) : last I P j ∈ tops I P := by
  rw [mem_tops,same_positions I P (last_mem I P j)]
  exact fun k hk => le_max' _ k hk

theorem top_last (j : Fin I.card) (hj : j ∈ tops I P) : last I P j = j :=
  le_antisymm ((mem_tops I P j).mp hj _ (last_mem I P j)) (le_max' _ _ (own I P j))

def rank : Fin (tops I P).card ↪o Fin I.card := (tops I P).orderEmbOfFin rfl

theorem rank_last (i : Fin (tops I P).card) : last I P (rank I P i) = rank I P i :=
  top_last I P _ (orderEmbOfFin_mem _ _ i)

theorem rank_covers (j : Fin I.card) :
    ∃ i, j ∈ positions I P (rank I P i) := by
  have hm : last I P j ∈ Set.range (rank I P) := by
    rw [rank,range_orderEmbOfFin]
    exact last_top I P j
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,by rw [hi,same_positions I P (last_mem I P j)]; exact own I P j⟩

theorem rank_sizes (i : Fin (tops I P).card) : 0 < (positions I P (rank I P i)).card :=
  card_pos.mpr ⟨_,own I P _⟩

def restore : OrderedFinpartition I.card where
  length := (tops I P).card
  partSize i := (positions I P (rank I P i)).card
  partSize_pos := rank_sizes I P
  emb i := (positions I P (rank I P i)).orderEmbOfFin rfl
  emb_strictMono i := (orderEmbOfFin _ _).strictMono
  parts_strictMono := by
    intro i j hij
    dsimp only
    rw [orderEmbOfFin_last rfl (rank_sizes I P i),orderEmbOfFin_last rfl (rank_sizes I P j)]
    change last I P (rank I P i) < last I P (rank I P j)
    rw [rank_last,rank_last]
    exact (rank I P).strictMono hij
  disjoint := by
    intro i _ j _ hij
    rw [Function.onFun,range_orderEmbOfFin,range_orderEmbOfFin]
    refine Set.disjoint_left.mpr fun k hi hj => hij ((rank I P).injective ?_)
    exact (rank_last I P i).symm.trans (((same_last I P (k := k) hi).symm.trans
      (same_last I P (k := k) hj)).trans (rank_last I P j))
  cover x := by
    obtain ⟨i,hi⟩ := rank_covers I P x
    exact ⟨i,by rw [range_orderEmbOfFin]; exact hi⟩

theorem block_restore (i : Fin (restore I P).length) :
    block I (restore I P) i = P.part (label I (rank I P i)) := by
  ext a
  by_cases ha : a ∈ I
  · obtain ⟨j,rfl⟩ := (mem_label I a).mp ha
    rw [label_in]
    change j ∈ Set.range ((positions I P (rank I P i)).orderEmbOfFin rfl) ↔ _
    rw [range_orderEmbOfFin,mem_coe,mem_positions]
  · exact iff_of_false (fun h => ha (block_subset I _ i h))
      (fun h => ha (P.subset (P.part_mem.mpr (label_mem I _)) h))

theorem forget_restore : forget I (restore I P) = P := by
  apply Finpartition.ext
  ext B
  rw [mem_parts]
  constructor
  · rintro ⟨i,rfl⟩
    rw [block_restore,Finpartition.part_mem]
    exact label_mem I _
  · intro hb
    obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hb
    obtain ⟨i,hi,hai⟩ := (forget I (restore I P)).exists_mem (P.subset hb ha)
    obtain ⟨k,rfl⟩ := (mem_parts I _ i).mp hi
    refine ⟨k,P.eq_of_mem_parts ?_ hb hai ha⟩
    rw [block_restore,Finpartition.part_mem]
    exact label_mem I _

def equiv : OrderedFinpartition I.card ≃ Finpartition I where
  toFun := forget I
  invFun := restore I
  left_inv π := injective_forget I (forget_restore I (forget I π))
  right_inv := forget_restore I

end Curvature.Optical.Partition
