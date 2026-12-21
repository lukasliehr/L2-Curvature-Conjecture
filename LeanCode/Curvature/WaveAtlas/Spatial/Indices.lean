import Curvature.Weighted.Products.Basic

/-!
# Counting the possible last coordinates of a derivative

For `st:fd203-3:spatial`, each positive multi-index occurs exactly
once for each of its nonzero entries. All counts multiply extended
nonnegative values so even an infinite integral admits this reindexing.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.WaveAtlas.Spatial

open Weighted
open Mixed (unitIndex)

def multiplicity (α : Index) := (Finset.univ.filter fun i => 0 < α i).card

theorem multiplicity_le (α : Index) : multiplicity α ≤ 3 :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)

theorem multiplicity_one {α : Index} (h : 1 ≤ degree α) : 1 ≤ multiplicity α := by
  apply Finset.card_pos.mpr
  by_contra hh
  have he : α = 0 := by
    funext i
    exact Nat.eq_zero_of_not_pos fun hi => hh ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  simp [he] at h

def step (m : ℕ) (i : Fin 3) (a : JetIndex m) : JetIndex (m+1) :=
  ⟨a.val + unitIndex i,mem_indices.mpr ((degree_step _ _).trans_le
    (Nat.add_le_add_right (mem_indices.mp a.property) 1))⟩

theorem successor_sum (m : ℕ) (i : Fin 3) (v : Index → ℝ≥0∞) :
    (∑ a : JetIndex m, v (a.val + unitIndex i)) =
      ∑ b : JetIndex (m+1), if 0 < b.val i then v b.val else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => step m i a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [step,unitIndex]⟩
  · intro a _ b _ he
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val he))
  · intro b hb
    have hi := (Finset.mem_filter.mp hb).2
    have he : unitIndex i ≤ b.val := by
      intro j
      by_cases hj : j = i
      · simpa only [hj,unitIndex,Pi.single_eq_same] using (show 1 ≤ b.val i from hi)
      · simp [unitIndex,Pi.single_eq_of_ne hj]
    have h₁ : b.val - unitIndex i + unitIndex i = b.val :=
      funext fun j => Nat.sub_add_cancel (he j)
    have h₂ : degree (b.val - unitIndex i) ≤ m := by
      apply Nat.le_of_succ_le_succ
      change degree (b.val - unitIndex i) + 1 ≤ m+1
      rw [← degree_step _ i,h₁]
      exact mem_indices.mp b.property
    exact ⟨⟨b.val-unitIndex i,mem_indices.mpr h₂⟩,Finset.mem_univ _,Subtype.ext h₁⟩

theorem counted_sum (m : ℕ) (v : Index → ℝ≥0∞) :
    (∑ a : JetIndex m, ∑ i : Fin 3, v (a.val + unitIndex i)) =
      ∑ b : JetIndex (m+1) with 1 ≤ degree b.val, (multiplicity b.val : ℝ≥0∞) * v b.val := by
  rw [Finset.sum_comm]
  simp_rw [successor_sum]
  rw [Finset.sum_comm,Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : 1 ≤ degree b.val
  · rw [if_pos hb,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  · have he : b.val = 0 := degree_eq_zero.mp (by omega)
    simp [he]

end Curvature.WaveAtlas.Spatial
