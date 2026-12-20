import Curvature.Calculus.Composition
import Mathlib.Order.WellFounded

/-!
# The leading term of the partition formula

Step 4 of Theorem 6.16 (`st:hilbert-a:implicit-ball`). The one-block
partition is unique, and in every other term all inner derivative orders
are strictly smaller than the order under consideration.
-/

open Finset
noncomputable section

namespace Curvature.Calculus

variable {n : ℕ}

def oneBlock (hn : 0 < n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := hn
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint _ _ _ _ h := (h (Subsingleton.elim _ _)).elim
  cover i := ⟨0, i, rfl⟩

theorem size_sum (π : OrderedFinpartition n) : ∑ i, π.partSize i = n := by
  simpa using π.sum_sigma_eq_sum (fun _ => (1 : ℕ))

theorem eq_oneBlock (hn : 0 < n) (π : OrderedFinpartition n) (h : π.length = 1) :
    π = oneBlock hn := by
  have hs := size_sum π
  rcases π with ⟨l, s, hp, e, hm, ho, hd, hc⟩
  change l = 1 at h
  subst l
  change ∑ i, s i = n at hs
  have hsize : s = fun _ => n := by
    funext i
    rw [Subsingleton.elim i 0]
    simpa using hs
  subst s
  have he : e = fun _ => id := by
    funext i j
    exact le_antisymm (hm i).apply_le (hm i).le_apply
  subst e
  rfl

def properPartitions (n : ℕ) : Finset (OrderedFinpartition n) :=
  univ.filter (fun π => 2 ≤ π.length)

@[simp] theorem mem_properPartitions (π : OrderedFinpartition n) :
    π ∈ properPartitions n ↔ 2 ≤ π.length := by simp [properPartitions]

theorem proper_eq (hn : 0 < n) : properPartitions n = univ.erase (oneBlock hn) := by
  ext π
  rw [mem_properPartitions, mem_erase, and_iff_left (mem_univ _)]
  constructor
  · intro h he
    rw [he] at h
    exact (by decide : ¬2 ≤ 1) h
  · intro h
    have := π.length_pos hn
    by_contra! hle
    exact h (eq_oneBlock hn π (by omega))

theorem partSize_lt {π : OrderedFinpartition n} (h : π ∈ properPartitions n)
    (i : Fin π.length) : π.partSize i < n := by
  have hlen := (mem_properPartitions π).mp h
  have hnon : Nontrivial (Fin π.length) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hlen)
  obtain ⟨j, hj⟩ := exists_ne i
  have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hj, mem_univ _⟩
  have hp := (π.partSize_pos j).trans_le
    (single_le_sum (f := π.partSize) (fun k _ => Nat.zero_le _) hj')
  have hs := add_sum_erase univ π.partSize (mem_univ i)
  rw [size_sum] at hs
  omega

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : G → F} {g : E → G} {x : E}

theorem oneBlock_term (hn : 0 < n) :
    chainTerm f g x (oneBlock hn) =
      (fderiv ℝ f (g x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n g x) := by
  ext v
  rw [chainTerm_apply]
  exact iteratedFDeriv_one_apply (fun _ => iteratedFDeriv ℝ n g x v)

theorem chain_split (hn : 0 < n) (hf : ContDiffAt ℝ n f (g x)) (hg : ContDiffAt ℝ n g x) :
    iteratedFDeriv ℝ n (f ∘ g) x =
      (fderiv ℝ f (g x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n g x) +
        ∑ π ∈ properPartitions n, chainTerm f g x π := by
  rw [chain_sum hf hg, proper_eq hn, ← oneBlock_term hn, add_sum_erase _ _ (mem_univ _)]

end Curvature.Calculus
