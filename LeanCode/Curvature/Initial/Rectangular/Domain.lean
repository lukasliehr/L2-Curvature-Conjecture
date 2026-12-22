import Curvature.Initial.Rectangular.Grid
import Curvature.Initial.Rectangular.Differences

/-!
# Rectangles clipped by the disk

For Lemma 62.12 (`st:initial-dd:near-supply:series`) the signs
are assigned once at the original point. Within each orthant the
absolute values of the nodes increase from zero. The top corner
therefore controls every point on the three difference intervals.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.Rectangular

open FIO (X)
set_option maxHeartbeats 480000

abbrev Orthant := Bool × Bool
abbrev Triple (n : ℕ) := Index n × Index n × Index n

def quadrant (u : Point) : Orthant := (side (u.2 0),side (u.2 1))

def corner (l L R : ℝ) (n : ℕ) (b : Orthant) (i j k : ℕ) :=
  point (node l L n i) (node 0 (orient b.1 R) n j) (node 0 (orient b.2 R) n k)

def rounded (l L R : ℝ) (n : ℕ) (u : Point) :=
  corner l L R n (quadrant u) (last L n (u.1-l)) (last R n |u.2 0|) (last R n |u.2 1|)

variable {l L R : ℝ} {n i j k : ℕ} {u : Point} {b : Orthant}

theorem smaller {u : Point} {r y z : ℝ} (hu : u ∈ box l L R)
    (hr : r ∈ Icc l (l+L)) (hy : |y| ≤ |u.2 0|) (hz : |z| ≤ |u.2 1|) :
    point r y z ∈ box l L R := by
  refine ⟨hr,mem_closedBall_zero_iff.mpr (le_trans ?_ (mem_closedBall_zero_iff.mp hu.2))⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [point_sq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simpa only [sq_abs] using add_le_add (pow_le_pow_left₀ (abs_nonneg _) hy 2)
    (pow_le_pow_left₀ (abs_nonneg _) hz 2)

private theorem abs_segment (s : ℝ) (n j : ℕ) {y : ℝ}
    (hy : y ∈ (grid 0 s n j).interval) : |y| ≤ |node 0 s n j| := by
  have he : |node 0 s n (j-1)| ≤ |node 0 s n j| := by
    rw [node_abs,node_abs]
    exact node_mono 0 (abs_nonneg _) _ (Nat.sub_le ..)
  exact abs_le.mpr ((convex_Icc _ _).segment_subset (abs_le.mp he)
    (abs_le.mp (le_refl |node 0 s n j|)) hy)

theorem rectangle_in_box (hL : 0 < L) (hc : corner l L R n b i j k ∈ box l L R)
    (r : ℝ) (hr : r ∈ (grid l L n i).interval)
    (y : ℝ) (hy : y ∈ (grid 0 (orient b.1 R) n j).interval)
    (z : ℝ) (hz : z ∈ (grid 0 (orient b.2 R) n k).interval) :
    point r y z ∈ box l L R := by
  have hlo : l ≤ node l L n (i-1) := by unfold node; exact le_add_of_nonneg_right (by positivity)
  have ht : node l L n (i-1) ≤ node l L n i := node_mono l hL.le _ (Nat.sub_le ..)
  have hu : node l L n i ∈ Icc l (l+L) := hc.1
  refine smaller hc ((convex_Icc _ _).segment_subset ⟨hlo,ht.trans hu.2⟩ hu hr) ?_ ?_
  · simpa [corner,point,Sobolev.axis] using abs_segment _ _ _ hy
  · simpa [corner,point,Sobolev.axis] using abs_segment _ _ _ hz

theorem corner_mem (hL : 0 < L) (hR : 0 < R) (hu : u ∈ box l L R)
    (hi : i ≤ last L n (u.1-l)) (hj : j ≤ last R n |u.2 0|) (hk : k ≤ last R n |u.2 1|) :
    corner l L R n b i j k ∈ box l L R := by
  refine smaller hu ?_ ?_ ?_
  · have hh := node_le hL (sub_nonneg.mpr hu.1.1) hi
    have hh' : node l L n i ≤ u.1 := by unfold node at hh ⊢; linarith
    exact ⟨by unfold node; exact le_add_of_nonneg_right (by positivity),hh'.trans hu.1.2⟩
  · rw [node_abs,orient_abs _ R hR.le]
    exact node_le hR (abs_nonneg _) hj
  · rw [node_abs,orient_abs _ R hR.le]
    exact node_le hR (abs_nonneg _) hk

theorem rounded_mem (hL : 0 < L) (hR : 0 < R) (hu : u ∈ box l L R) (n : ℕ) :
    rounded l L R n u ∈ box l L R :=
  corner_mem hL hR hu le_rfl le_rfl le_rfl

theorem rounded_tendsto (hL : 0 < L) (hR : 0 < R) (hu : u ∈ box l L R) :
    Tendsto (fun n => rounded l L R n u) atTop (𝓝 u) := by
  have hr := last_tendsto hL (sub_nonneg.mpr hu.1.1) l L
  rw [div_mul_cancel₀ _ hL.ne',show l + (u.1-l) = u.1 by ring] at hr
  have h := hr.prodMk_nhds (((signed_tendsto hR (u.2 0)).smul
    (tendsto_const_nhds (x := Sobolev.axis (0 : Fin 2)))).add
    ((signed_tendsto hR (u.2 1)).smul (tendsto_const_nhds (x := Sobolev.axis (1 : Fin 2)))))
  change Tendsto (fun n => rounded l L R n u) atTop (𝓝 (point u.1 (u.2 0) (u.2 1))) at h
  rwa [point_eq] at h

end Curvature.Initial.Rectangular
