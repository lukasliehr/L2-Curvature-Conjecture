import Curvature.Initial.GlobalGram.Windows
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The long-range estimate in one order

For `st:scalar-assembly:global-Gram-thm`, split the positive
differences into windows of six consecutive integers. The initial
weight is exactly 2⁻ᴶ. The arithmetic bound on a sparse finite
matrix also gives absolute summability over all long pairs.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalGram

def far (I : Finset ℕ) (J j : ℕ) := I.filter fun k => k + 6 * J < j
def pack (I : Finset ℕ) (l j : ℕ) := window I (6*l+1) (6*(l+1)) j

variable {I : Finset ℕ} {J j k : ℕ}

theorem mem_far : k ∈ far I J j ↔ k ∈ I ∧ k + 6 * J < j := Finset.mem_filter

private theorem covered_far (J : ℕ) (I : Finset ℕ) (n : ℕ) (hI : ∀ i ∈ I, i < n)
    (F : ℕ → ℕ → ℝ) (hf : ∀ j k, 0 ≤ F j k) (j : ℕ) (hj : j ∈ I) :
    ∑ k ∈ far I J j, F j k ≤
      ∑ t ∈ Finset.range n, ∑ k ∈ pack I (J+t) j, F j k := by
  let G := fun k t => if k ∈ pack I (J+t) j then F j k else 0
  have hg (k t) : 0 ≤ G k t := by unfold G; split; exact hf j k; exact le_rfl
  calc
    _ ≤ ∑ k ∈ far I J j, ∑ t ∈ Finset.range n, G k t := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hk,hl⟩ := mem_far.mp hk
      let t := (j-k-1)/6-J
      have ht : t ∈ Finset.range n := Finset.mem_range.mpr (by have := hI j hj; unfold t; omega)
      have hp : k ∈ pack I (J+t) j := mem_window.mpr ⟨hk,by unfold t; omega,by unfold t; omega⟩
      exact (show F j k = G k t from (if_pos hp).symm).trans_le
        (Finset.single_le_sum (f := G k) (fun u _ => hg k u) ht)
    _ ≤ ∑ k ∈ I, ∑ t ∈ Finset.range n, G k t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun k _ _ => Finset.sum_nonneg fun t _ => hg k t
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have he : I.filter (fun k => k ∈ pack I (J+t) j) = pack I (J+t) j :=
        Finset.filter_mem_eq_inter.trans
          (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
      unfold G
      rw [← Finset.sum_filter,he]

private theorem dyadic_sum (J n : ℕ) :
    ∑ t ∈ Finset.range n, ((2:ℝ)^(J+t))⁻¹ ≤ 2 * ((2:ℝ)^J)⁻¹ := by
  have he : ∑ t ∈ Finset.range n, ((2:ℝ)^(J+t))⁻¹ =
      2 * ((2:ℝ)^J)⁻¹ - 2 * ((2:ℝ)^(J+n))⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,← Nat.add_assoc,pow_succ,mul_inv_rev]
      ring
  exact he.trans_le (sub_le_self _ (by positivity))

variable {R : ℝ} {x : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

theorem pack_bound (hR : 0 ≤ R)
    (h : ∀ j k l : ℕ, 6*l < j-k → F j k ≤ R * ((2:ℝ)^l)⁻¹ * x j * x k)
    (I : Finset ℕ) (l : ℕ) :
    ∑ j ∈ I, ∑ k ∈ pack I l j, F j k ≤
      ((2:ℝ)^l)⁻¹ * (6 * R * ∑ j ∈ I, x j ^ 2) := by
  calc
    _ ≤ R * ((2:ℝ)^l)⁻¹ * ∑ j ∈ I, ∑ k ∈ pack I l j, x j * x k := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k hk => ?_
      rw [← mul_assoc]
      exact h j k l (by have := (mem_window.mp hk).2.1; omega)
    _ ≤ R * ((2:ℝ)^l)⁻¹ * (((6*(l+1)+1-(6*l+1) : ℕ) : ℝ) * ∑ j ∈ I, x j ^ 2) :=
      mul_le_mul_of_nonneg_left (window_product I _ _ x) (by positivity)
    _ = _ := by rw [show 6*(l+1)+1-(6*l+1) = 6 by omega]; push_cast; ring

theorem long_bound (hR : 0 ≤ R) (hf : ∀ j k, 0 ≤ F j k)
    (h : ∀ j k l : ℕ, 6*l < j-k → F j k ≤ R * ((2:ℝ)^l)⁻¹ * x j * x k)
    (I : Finset ℕ) (J : ℕ) :
    ∑ j ∈ I, ∑ k ∈ far I J j, F j k ≤
      12 * R * ((2:ℝ)^J)⁻¹ * ∑ j ∈ I, x j ^ 2 := by
  let n := I.sup id + 1
  have hI : ∀ i ∈ I, i < n := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  refine (Finset.sum_le_sum (covered_far J I n hI F hf)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun t _ => pack_bound hR h I (J+t)).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (dyadic_sum J n) (by positivity :
    0 ≤ 6 * R * ∑ i ∈ I, x i ^ 2)).trans_eq (by ring)

abbrev LongPairs (J : ℕ) := {p : ℕ × ℕ // p.2 + 6*J < p.1}

theorem long_series (J : ℕ) (hf : ∀ j k, 0 ≤ F j k) {C : ℝ}
    (h : ∀ I : Finset ℕ, ∑ j ∈ I, ∑ k ∈ far I J j, F j k ≤ C) :
    Summable (fun p : LongPairs J => F p.val.1 p.val.2) ∧
    ∑' p : LongPairs J, F p.val.1 p.val.2 ≤ C := by
  let g := fun p : ℕ × ℕ => if p.2 + 6*J < p.1 then F p.1 p.2 else 0
  have hg (p) : 0 ≤ g p := by unfold g; split; exact hf _ _; exact le_rfl
  have hb (S : Finset (LongPairs J)) : ∑ p ∈ S, F p.val.1 p.val.2 ≤ C := by
    let I := S.image (fun p => p.val.1) ∪ S.image (fun p => p.val.2)
    have hs : S.image Subtype.val ⊆ I ×ˢ I := by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)⟩
    calc
      _ = ∑ p ∈ S.image Subtype.val, g p := by
        rw [Finset.sum_image Subtype.val_injective.injOn]
        exact Finset.sum_congr rfl fun p _ => (if_pos p.property).symm
      _ ≤ ∑ p ∈ I ×ˢ I, g p :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hg p)
      _ ≤ C := by
        rw [Finset.sum_product]
        simpa only [g,far,Finset.sum_filter] using h I
  have hs := summable_of_sum_le (f := fun p : LongPairs J => F p.val.1 p.val.2)
    (fun p => hf _ _) hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩

end Curvature.Initial.GlobalGram
