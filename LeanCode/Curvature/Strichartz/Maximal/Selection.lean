import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Exact threefold covering for a finite set of balls

In `st:strichartz-abs-a:vitali`, take a largest radius before
discarding the intersecting balls. Each discarded ball lies in
the triple of that chosen ball. This retains the factor three in
the weak estimate, including for families with tied radii.
-/

open Metric Set

namespace Curvature.Strichartz

theorem vitali {ι E : Type*} [PseudoMetricSpace E] (x : ι → E) (r : ι → ℝ)
    (F : Finset ι) :
    ∃ S : Finset ι, S ⊆ F ∧ (↑S : Set ι).PairwiseDisjoint (fun i => ball (x i) (r i)) ∧
      (⋃ i ∈ F, ball (x i) (r i)) ⊆ ⋃ i ∈ S, ball (x i) (3 * r i) := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with hF|hF
    · subst F
      exact ⟨∅,by simp⟩
    obtain ⟨i,hi,hmax⟩ := F.exists_max_image r hF
    by_cases hr : 0 < r i
    · let T := F.filter fun j => Disjoint (ball (x i) (r i)) (ball (x j) (r j))
      have ht : T ⊂ F := by
        refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
        have hd := (Finset.mem_filter.mp (h hi)).2
        exact disjoint_left.mp hd (mem_ball_self hr) (mem_ball_self hr)
      obtain ⟨S,hS,hd,hc⟩ := ih T ht
      refine ⟨insert i S,Finset.insert_subset hi (hS.trans ht.1),?_,?_⟩
      · rw [Finset.coe_insert]
        exact hd.insert fun j hj _ => (Finset.mem_filter.mp (hS hj)).2
      intro y hy
      obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp hy
      by_cases h : Disjoint (ball (x i) (r i)) (ball (x j) (r j))
      · obtain ⟨k,hk,hyk⟩ := mem_iUnion₂.mp (hc (mem_iUnion₂.mpr
          ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩,hy⟩))
        exact mem_iUnion₂.mpr ⟨k,Finset.mem_insert_of_mem hk,hyk⟩
      have hh := dist_lt_add_of_nonempty_ball_inter_ball (not_disjoint_iff_nonempty_inter.mp h)
      refine mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,mem_ball.mpr ?_⟩
      rw [dist_comm]
      exact lt_of_le_of_lt (dist_triangle (x i) (x j) y)
        (by linarith only [hh,hmax j hj,dist_comm y (x j),mem_ball.mp hy])
    refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    intro y hy
    obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp hy
    exact (hr ((dist_nonneg.trans_lt (mem_ball.mp hy)).trans_le (hmax j hj))).elim

end Curvature.Strichartz
