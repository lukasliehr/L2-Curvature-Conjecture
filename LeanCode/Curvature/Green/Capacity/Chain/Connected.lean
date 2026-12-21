import Curvature.Green.Capacity.Cube.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Connected finite subcovers and the number of overlaps

For `st:green:chain-poincare` and `st:green:core-capacity`, use
closure under intersecting neighbours as the graph connectedness
criterion. Each new vertex may enlarge a difference of means by at
most one edge bound. This gives m − 1 even for a single vertex.
-/

open Filter Set
noncomputable section

namespace Curvature.Green.Capacity

variable {ι Y : Type*} {U : ι → Set Y} {r : ι} {s t : Set ι}

/-- Induction along the graph of nonempty pairwise overlaps. -/
structure Joined (U : ι → Set Y) (r : ι) (s : Set ι) : Prop where
  root : r ∈ s
  reach : ∀ P : ι → Prop, P r →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (U i ∩ U j).Nonempty → P i → P j) →
    ∀ i ∈ s, P i

namespace Joined

theorem single (U : ι → Set Y) (r : ι) : Joined U r {r} :=
  ⟨rfl,fun _ hr _ _ hi => (mem_singleton_iff.mp hi).symm ▸ hr⟩

theorem union (hs : Joined U r s) (ht : Joined U r t) : Joined U r (s ∪ t) := by
  refine ⟨Or.inl hs.root,?_⟩
  intro P hr had i hi
  rcases hi with h|h
  · exact hs.reach P hr (fun i hi j hj => had i (Or.inl hi) j (Or.inl hj)) i h
  · exact ht.reach P hr (fun i hi j hj => had i (Or.inr hi) j (Or.inr hj)) i h

theorem attach (hs : Joined U r s) {i j : ι} (hi : i ∈ s) (he : (U i ∩ U j).Nonempty) :
    Joined U r (insert j s) := by
  refine ⟨mem_insert_of_mem _ hs.root,?_⟩
  intro P hr had k hk
  have hh := hs.reach P hr (fun a ha b hb =>
    had a (mem_insert_of_mem _ ha) b (mem_insert_of_mem _ hb))
  rcases mem_insert_iff.mp hk with rfl|h
  · by_cases h : i = k
    · exact h ▸ hh _ hi
    · exact had i (mem_insert_of_mem _ hi) k (mem_insert _ _) h he (hh _ hi)
  · exact hh _ h

theorem subtype (h : Joined U r s) :
    Joined (fun i : s => U i.val) ⟨r,h.root⟩ univ := by
  refine ⟨trivial,?_⟩
  intro P hr he i _
  refine h.reach (fun k => ∀ hk : k ∈ s, P ⟨k,hk⟩) (fun _ => hr) ?_ i.val i.property i.property
  intro j hj k hk hn hy hp _
  exact he ⟨j,hj⟩ trivial ⟨k,hk⟩ trivial (fun h => hn (congrArg Subtype.val h)) hy (hp hj)

theorem bound [Fintype ι] (h : Joined U r univ) (f : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ i j, i ≠ j → (U i ∩ U j).Nonempty → |f i - f j| ≤ a) (i : ι) :
    |f i - f r| ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * a := by
  classical
  let Good (s : Finset ι) :=
    r ∈ s ∧ ∀ j ∈ s, |f j - f r| ≤ ((s.card - 1 : ℕ) : ℝ) * a
  let A := Finset.univ.filter Good
  have hm (s : Finset ι) : s ∈ A ↔ Good s := by simp [A]
  have hn : A.Nonempty := ⟨{r},(hm _).mpr (by simp [Good])⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image A Finset.card hn
  obtain ⟨hr,hh⟩ := (hm _).mp hs
  have card : 0 < s.card := Finset.card_pos.mpr ⟨_,hr⟩
  have hi : i ∈ s := by
    refine h.reach (· ∈ s) hr ?_ i trivial
    intro j _ k _ hjk hy hj
    by_contra hk
    have hg : insert k s ∈ A := by
      refine (hm _).mpr ⟨Finset.mem_insert_of_mem hr,fun l hl => ?_⟩
      rw [Finset.card_insert_of_notMem hk,Nat.add_sub_cancel]
      rcases Finset.mem_insert.mp hl with rfl|hl
      · refine (abs_sub_le (f l) (f j) (f r)).trans ?_
        rw [abs_sub_comm (f l)]
        have hd := add_le_add (he j l hjk hy) (hh j hj)
        rw [Nat.cast_sub card,Nat.cast_one] at hd
        linarith
      · exact (hh l hl).trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le _ _)) ha)
    have hc := hmax _ hg
    rw [Finset.card_insert_of_notMem hk] at hc
    omega
  exact (hh i hi).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le_sub_right (Finset.card_le_univ s) _)) ha)

variable [TopologicalSpace Y] [PreconnectedSpace Y]

theorem finite_cover (U : ι → Set Y) (r : ι)
    (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty)
    (hc : ∀ x, ∃ i, x ∈ U i) {K : Set Y} (hk : IsCompact K) :
    ∃ s : Finset ι, Joined U r (s : Set ι) ∧ K ⊆ ⋃ i ∈ s, U i := by
  classical
  let Good (i : ι) := ∃ s : Finset ι, i ∈ s ∧ Joined U r (s : Set ι)
  have hr : Good r := ⟨{r},by simp,by simpa using single U r⟩
  have hg (i : ι) : Good i := by
    by_contra h
    let V := ⋃ j, ⋃ _ : Good j, U j
    let W := ⋃ j, ⋃ _ : ¬Good j, U j
    have hv : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
    have hw : IsOpen W := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
    have he : univ ⊆ V ∪ W := by
      intro x _
      obtain ⟨j,hj⟩ := hc x
      by_cases hj' : Good j
      · exact Or.inl (mem_iUnion₂.mpr ⟨j,hj',hj⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨j,hj',hj⟩)
    obtain ⟨x,hx⟩ := hn r
    obtain ⟨y,hy⟩ := hn i
    obtain ⟨p,_,hp,hq⟩ := isPreconnected_univ V W hv hw he
      ⟨x,trivial,mem_iUnion₂.mpr ⟨r,hr,hx⟩⟩ ⟨y,trivial,mem_iUnion₂.mpr ⟨i,h,hy⟩⟩
    obtain ⟨j,⟨s,hj,hs⟩,hp⟩ := mem_iUnion₂.mp hp
    obtain ⟨k,hnk,hq⟩ := mem_iUnion₂.mp hq
    exact hnk ⟨insert k s,Finset.mem_insert_self _ _,by
      rw [Finset.coe_insert]
      exact hs.attach hj ⟨p,hp,hq⟩⟩
  have hh (t : Finset ι) : ∃ s : Finset ι, Joined U r (s : Set ι) ∧ t ⊆ s := by
    induction t using Finset.induction_on with
    | empty => exact ⟨{r},by simpa using single U r,Finset.empty_subset _⟩
    | @insert i t _ ih =>
      obtain ⟨s,hs,ht⟩ := ih
      obtain ⟨u,hi,hu⟩ := hg i
      refine ⟨s ∪ u,by rw [Finset.coe_union]; exact hs.union hu,?_⟩
      exact Finset.insert_subset (Finset.mem_union.mpr (Or.inr hi))
        (ht.trans Finset.subset_union_left)
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr (hc x))
  obtain ⟨s,hs,hh⟩ := hh t
  refine ⟨s,hs,fun x hx => ?_⟩
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion₂.mpr ⟨i,hh hi,hu⟩

end Joined
end Curvature.Green.Capacity
