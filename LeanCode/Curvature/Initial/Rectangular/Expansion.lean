import Curvature.Initial.Rectangular.Cells

/-!
# The finite expansion at a rounded point

Lemma 62.12 (`st:initial-dd:near-supply:series`). Exactly one
orthant contributes. Inside that orthant every selected upper
corner lies in the disk. Telescoping therefore recovers the
actual value at the rounded argument.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.Rectangular

open FIO (X)
set_option maxHeartbeats 480000

variable {l L R : ℝ} {n : ℕ} {u : Point}

private theorem telescope_three (f : Point → ℂ) (l L R : ℝ) (n : ℕ) (b : Orthant)
    {r y z : ℕ} (hr : r ≤ n+1) (hy : y ≤ n+1) (hz : z ≤ n+1) :
    (∑ t : Triple n, if t.1.val ≤ r ∧ t.2.1.val ≤ y ∧ t.2.2.val ≤ z then
      value l L R n (b,t) f else 0) = f (corner l L R n b r y z) := by
  let Y := orient b.1 R
  let Z := orient b.2 R
  let F := fun r y z => f (point r y z)
  have he := telescope l L n (fun t => F t (node 0 Y n y) (node 0 Z n z)) hr
  refine Eq.trans ?_ he
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ≤ r
  · rw [if_pos hi]
    have he' := telescope 0 Y n
      (fun t => (grid l L n i).act (fun s => F s t (node 0 Z n z))) hy
    refine Eq.trans ?_ he'
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val ≤ y
    · simp only [hi,hj,true_and,if_true]
      exact telescope 0 Z n (fun t => (grid 0 Y n j).act
        fun s => (grid l L n i).act fun v => F v s t) hz
    · simp [hj]
  · simp [hi]

theorem selected (hL : 0 < L) (hR : 0 < R) (hu : u ∈ box l L R)
    (n : ℕ) (f : X → Point → ℂ) (x : X) :
    (∑ c : Cell n, (active l L R n c).indicator (fun _ => coeff l L R f n c x) u) =
      f x (rounded l L R n u) := by
  have h₁ := last_le hL (show u.1 - l ≤ L by linarith only [hu.1.2]) n
  have h₂ (i : Fin 2) := last_le hR
    (show |u.2 i| ≤ R from (PiLp.norm_apply_le u.2 i).trans (mem_closedBall_zero_iff.mp hu.2)) n
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (quadrant u)]
  · refine Eq.trans ?_ (telescope_three (f x) l L R n (quadrant u) h₁ (h₂ 0) (h₂ 1))
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.1.val ≤ last L n (u.1-l) ∧ t.2.1.val ≤ last R n |u.2 0| ∧
        t.2.2.val ≤ last R n |u.2 1|
    · have he : u ∈ active l L R n (quadrant u,t) := ⟨rfl,h⟩
      have hh : upper l L R n (quadrant u,t) ∈ box l L R :=
        corner_mem hL hR hu h.1 h.2.1 h.2.2
      rw [indicator_of_mem he,if_pos h,coeff,if_pos hh]
    · have he : u ∉ active l L R n (quadrant u,t) := fun h' => h h'.2
      rw [indicator_of_notMem he,if_neg h]
  · intro b _ hb
    exact Finset.sum_eq_zero fun t _ => indicator_of_notMem (fun hu => hb hu.1.symm) _
  · simp

theorem limit (hL : 0 < L) (hR : 0 < R) (hu : u ∈ box l L R)
    {f : X → Point → ℂ} (x : X) (hf : ContinuousOn (f x) (box l L R)) :
    Tendsto (fun n => ∑ c : Cell n, (active l L R n c).indicator
      (fun _ => coeff l L R f n c x) u) atTop (𝓝 (f x u)) := by
  simp_rw [selected hL hR hu]
  apply (hf u hu).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨rounded_tendsto hL hR hu,
    .of_forall fun _ => rounded_mem hL hR hu _⟩

end Curvature.Initial.Rectangular
