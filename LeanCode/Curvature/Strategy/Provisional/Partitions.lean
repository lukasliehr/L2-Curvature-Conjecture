import Curvature.Initial.ScalarAssembly.Partitions

/-!
# Coarse and fine angular partitions exist

For `st:fd152-1:cap-preparation`. A maximal separated subset of a finite cover of the sphere is a
net at twice its separation. Removing the earlier caps from each cap of a finite cover gives Borel
indicators which sum to one everywhere.
-/

open Metric Set
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Sphere)
open Initial.ScalarAssembly (cap Partition Fine Partitions)

/-- A finite set of directions with mutual distances at least `h`, whose `2h` caps cover. -/
theorem exists_net {h : ℝ} (hh : 0 < h) : ∃ Z : Finset Sphere,
    (∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → h ≤ dist i j) ∧ ∀ w, ∃ i ∈ Z, dist w i ≤ 2 * h := by
  classical
  obtain ⟨N,-,hf,hc⟩ := (isCompact_univ : IsCompact (univ : Set Sphere)).finite_cover_balls hh
  let F := hf.toFinset.powerset.filter fun Z => ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → h ≤ dist i j
  obtain ⟨Z,hZ,hm⟩ := F.exists_max_image Finset.card ⟨∅,by simp [F]⟩
  obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hZ
  refine ⟨Z,hd,fun w => ?_⟩
  obtain ⟨n,hn,hw⟩ := mem_iUnion₂.mp (hc (mem_univ w))
  by_cases he : ∃ i ∈ Z, dist n i < h
  · obtain ⟨i,hi,hni⟩ := he
    exact ⟨i,hi,by linarith only [dist_triangle w n i,mem_ball.mp hw,hni]⟩
  push Not at he
  have hz : n ∉ Z := fun hz => (he n hz).not_gt (by rwa [dist_self])
  refine absurd (hm (insert n Z) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset (hf.mem_toFinset.mpr hn)
      (Finset.mem_powerset.mp hs)),fun i hi j hj hij => ?_⟩)) ?_
  · rcases Finset.mem_insert.mp hi with rfl|hi' <;> rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact absurd rfl hij
    · exact he j hj'
    · rw [dist_comm]
      exact he i hi'
    · exact hd i hi' j hj' hij
  · rw [Finset.card_insert_of_notMem hz]
    lia

/-- Every finite cover by closed caps carries a Borel partition of unity with those supports. -/
theorem exists_partition {ι : Type*} [Fintype ι] (ν : ι → Sphere) {r : ℝ}
    (h : ∀ w, ∃ i, dist w (ν i) ≤ r) : Nonempty (Partition ν r) := by
  classical
  let e := Fintype.equivFin ι
  let A : ι → Set Sphere := fun i => cap (ν i) r \ ⋃ j ∈ {j | e j < e i}, cap (ν j) r
  have hA (i) : MeasurableSet (A i) := measurableSet_closedBall.diff
    (MeasurableSet.biUnion (Set.to_countable _) fun _ _ => measurableSet_closedBall)
  refine ⟨⟨fun i => (A i).indicator 1,fun i => measurable_one.indicator (hA i),
    fun i w => indicator_nonneg (fun _ _ => zero_le_one) w,fun w => ?_,
    fun i => closure_minimal (fun w hw => ?_) isClosed_closedBall⟩⟩
  · obtain ⟨i,hi,hm⟩ := (Finset.univ.filter fun i => dist w (ν i) ≤ r).exists_min_image e
      ((h w).imp fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    have hi' := (Finset.mem_filter.mp hi).2
    have hw : w ∈ A i := ⟨hi',fun hu => by
      obtain ⟨j,hj,hw⟩ := mem_iUnion₂.mp hu
      exact (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)).not_gt hj⟩
    rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (fun hw' => ?_) _)
      (fun hn => absurd (Finset.mem_univ i) hn),indicator_of_mem hw,Pi.one_apply]
    have hl := hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw'.1⟩)
    exact hw'.2 (mem_iUnion₂.mpr ⟨i,lt_of_le_of_ne hl fun he => hj (e.injective he).symm,hi'⟩)
  · by_contra hn
    exact hw (indicator_of_notMem (fun hw' => hn hw'.1) _)

/-- The coarse partition at scale `1/16` and all fine partitions of a common constant. -/
theorem exists_partitions : Nonempty Partitions := by
  obtain ⟨Z,-,hZ⟩ := exists_net (h := 1/32) (by norm_num)
  let e := Z.equivFin
  obtain ⟨α⟩ := exists_partition (fun s : Fin Z.card => (e.symm s).val) (r := 1/16) fun w => by
    obtain ⟨i,hi,hw⟩ := hZ w
    exact ⟨e ⟨i,hi⟩,by rw [e.symm_apply_apply]; linarith only [hw]⟩
  have hN : 1 ≤ Z.card := by
    obtain ⟨w⟩ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
    obtain ⟨i,hi,-⟩ := hZ w
    exact Finset.card_pos.mpr ⟨i,hi⟩
  have hf (h : Initial.ScalarAssembly.Width) : Nonempty (Fine 2 h) := by
    obtain ⟨W,hs,hW⟩ := exists_net h.property.1
    obtain ⟨η⟩ := exists_partition (fun i : W => i.val) (r := 2 * h.val) fun w => by
      obtain ⟨i,hi,hw⟩ := hW w
      exact ⟨⟨i,hi⟩,hw⟩
    exact ⟨⟨W,fun i j hij => hs _ i.property _ j.property (Subtype.coe_injective.ne hij),η⟩⟩
  exact ⟨⟨1,1/16,2,by norm_num,by norm_num,by norm_num,Z.card,hN,_,α,fun h => (hf h).some⟩⟩

end Curvature.Strategy.Provisional
