import Curvature.Harmonic.Flat.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Gluing local distance maps

For `sc:harmonic:flat-development`, use the same gluing argument
for one enlargement and for the final passage to all radii. Two
intersecting balls of the same radius have an interior midpoint
which also belongs to every convex set containing the two centres.
-/

open Filter Metric Set
open scoped Topology
noncomputable section

namespace Curvature.Harmonic.Flat

variable {Y : Type*} [MetricSpace Y] {s : Set X} {r h : ℝ} {a b : X}

/-- A coherent family of total representatives yields a total
representative that is locally isometric on the covered open set. -/
theorem Local.glue [Nonempty Y] {ι : Type*} {U : ι → Set X} {F : ι → X → Y}
    (hF : ∀ i, Local (F i) (U i))
    (he : ∀ i j, EqOn (F i) (F j) (U i ∩ U j))
    (hs : IsOpen s) (hcov : ∀ x ∈ s, ∃ i, x ∈ U i) :
    ∃ G : X → Y, Local G s ∧ ∀ i, EqOn G (F i) (U i) := by
  classical
  have hex (x : X) : ∃ y : Y, ∀ i, x ∈ U i → y = F i x := by
    by_cases h : ∃ i, x ∈ U i
    · obtain ⟨i,hi⟩ := h
      exact ⟨F i x,fun j hj => he i j ⟨hi,hj⟩⟩
    · exact ⟨Classical.arbitrary Y,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose G hG using hex
  refine ⟨G,fun x hx => ?_,fun i x hx => hG x i hx⟩
  obtain ⟨i,hi⟩ := hcov x hx
  obtain ⟨r,hr,hsub,hd⟩ := hF i x hi
  obtain ⟨t,ht,hts⟩ := Metric.isOpen_iff.mp hs x hx
  have hr' : ball x (min t r) ⊆ ball x r := ball_subset_ball (min_le_right _ _)
  refine ⟨min t r,lt_min ht hr,(ball_subset_ball (min_le_left _ _)).trans hts,?_⟩
  intro u hu v hv
  rw [hG u i (hsub (hr' hu)), hG v i (hsub (hr' hv))]
  exact hd u (hr' hu) v (hr' hv)

/-- The domain of the enlarged map is the open h-neighbourhood of
the original ball, even arbitrarily close to its outer sphere. -/
theorem ball_cover (hr : 0 < r) (hh : 0 < h) (x : X) (hx : x ∈ ball (0 : X) (r+h)) :
    ∃ u : ball (0 : X) r, x ∈ ball (u : X) h := by
  rw [add_comm, ← _root_.thickening_ball hh hr, mem_thickening_iff] at hx
  obtain ⟨u,hu,hu'⟩ := hx
  exact ⟨⟨u,hu⟩,hu'⟩

theorem midpoint_overlap (hab : (ball a h ∩ ball b h).Nonempty) :
    midpoint ℝ a b ∈ ball a h ∩ ball b h := by
  have hd := dist_lt_add_of_nonempty_ball_inter_ball hab
  rw [mem_inter_iff, mem_ball, mem_ball, dist_midpoint_left, dist_midpoint_right]
  norm_num
  linarith

end Curvature.Harmonic.Flat
