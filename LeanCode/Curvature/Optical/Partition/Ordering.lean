import Curvature.Optical.Partition.Blocks

/-!
# Uniqueness of the order of the blocks

Record each block by the largest position of a label belonging
to it. Strict monotonicity recovers the order both for these
positions and then inside each associated block.
-/

open Finset
noncomputable section

namespace Curvature.Optical.Partition

variable {n : ℕ}

def peak (π : OrderedFinpartition n) (i : Fin π.length) :=
  π.emb i ⟨π.partSize i - 1,Nat.sub_one_lt_of_lt (π.partSize_pos i)⟩

theorem peak_in (π : OrderedFinpartition n) (i : Fin π.length) :
    peak π i ∈ Set.range (π.emb i) := Set.mem_range_self _

theorem le_peak (π : OrderedFinpartition n) (i : Fin π.length)
    {j : Fin n} (hj : j ∈ Set.range (π.emb i)) : j ≤ peak π i := by
  obtain ⟨k,rfl⟩ := hj
  apply (π.emb_strictMono i).monotone
  exact Nat.le_sub_one_of_lt k.isLt

private theorem matching_card {m k : ℕ} {f : Fin m → Fin n} {g : Fin k → Fin n}
    (hf : StrictMono f) (hg : StrictMono g) (he : Set.range f = Set.range g) : m = k := by
  have hh : Nat.card (Set.range f) = Nat.card (Set.range g) := by rw [he]
  rw [Nat.card_range_of_injective hf.injective,Nat.card_range_of_injective hg.injective] at hh
  simpa using hh

theorem ordered_ext {π σ : OrderedFinpartition n}
    (h : Set.range (peak π) = Set.range (peak σ))
    (he : ∀ i j, peak π i = peak σ j → Set.range (π.emb i) = Set.range (σ.emb j)) :
    π = σ := by
  have hp : StrictMono (peak π) := π.parts_strictMono
  have hq : StrictMono (peak σ) := σ.parts_strictMono
  have hl := matching_card hp hq h
  rcases π with ⟨m,s,hs,e,hm,ho,hd,hc⟩
  rcases σ with ⟨m',s',hs',e',hm',ho',hd',hc'⟩
  change m = m' at hl
  subst m'
  have heq (i : Fin m) : Set.range (e i) = Set.range (e' i) :=
    he i i (congrFun ((hp.range_inj hq).mp h) i)
  have he' : s = s' := funext fun i => matching_card (hm i) (hm' i) (heq i)
  subst s'
  have hen : e = e' := funext fun i => ((hm i).range_inj (hm' i)).mp (heq i)
  subst e'
  rfl

variable {ι : Type*} [DecidableEq ι] (I : Finset ι)

/-- All positions in the block containing position j. -/
def positions (P : Finpartition I) (j : Fin I.card) : Finset (Fin I.card) :=
  univ.filter fun k => label I k ∈ P.part (label I j)

@[simp] theorem mem_positions (P : Finpartition I) (j k : Fin I.card) :
    k ∈ positions I P j ↔ label I k ∈ P.part (label I j) := by simp [positions]

theorem own (P : Finpartition I) (j : Fin I.card) : j ∈ positions I P j :=
  (mem_positions I P j j).mpr (P.mem_part_self.mpr (label_mem I j))

def tops (P : Finpartition I) : Finset (Fin I.card) :=
  univ.filter fun j => ∀ k ∈ positions I P j, k ≤ j

@[simp] theorem mem_tops (P : Finpartition I) (j : Fin I.card) :
    j ∈ tops I P ↔ ∀ k ∈ positions I P j, k ≤ j := by simp [tops]

theorem positions_eq (π : OrderedFinpartition I.card) (i : Fin π.length)
    {j : Fin I.card} (hj : j ∈ Set.range (π.emb i)) :
    (positions I (forget I π) j : Set (Fin I.card)) = Set.range (π.emb i) := by
  have he := (forget I π).part_eq_of_mem (block_mem I π i) ((label_in I π j i).mpr hj)
  ext a
  rw [mem_coe,mem_positions,he,label_in]

theorem peaks_eq (π : OrderedFinpartition I.card) :
    Set.range (peak π) = (tops I (forget I π) : Set (Fin I.card)) := by
  ext j
  rw [mem_coe,mem_tops]
  constructor
  · rintro ⟨i,rfl⟩ a ha
    exact le_peak π i ((positions_eq I π i (peak_in π i)) ▸
      (show a ∈ (positions I (forget I π) (peak π i) : Set (Fin I.card)) from ha))
  · intro hm
    obtain ⟨i,hi⟩ := π.cover j
    refine ⟨i,le_antisymm (hm _ ?_) (le_peak π i hi)⟩
    rw [← mem_coe,positions_eq I π i hi]
    exact peak_in π i

theorem injective_forget : Function.Injective (forget I) := by
  intro π σ he
  refine ordered_ext (by rw [peaks_eq I π,peaks_eq I σ,he]) ?_
  intro i j hh
  rw [← positions_eq I π i (peak_in π i),← positions_eq I σ j (peak_in σ j),he,hh]

end Curvature.Optical.Partition
