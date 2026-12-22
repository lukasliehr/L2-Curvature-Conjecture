import Curvature.Initial.Rectangular.Edge
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# One-dimensional grids and telescoping

For Lemma 62.12 (`st:initial-dd:near-supply:series`) take n+1
subintervals and include both endpoints. A negative signed side
length traverses the same grid in the opposite direction. Rounding
always uses the absolute distance from the initial endpoint.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.Rectangular

open FIO (X)
set_option maxHeartbeats 480000

abbrev Index (n : ℕ) := Fin (n+2)

def node (l s : ℝ) (n k : ℕ) := l + (k:ℝ) / (n+1:ℕ) * s

def grid (l s : ℝ) (n k : ℕ) : Edge :=
  ⟨node l s n (k-1),node l s n k,decide (k ≠ 0)⟩

def last (s : ℝ) (n : ℕ) (u : ℝ) : ℕ := ⌊(u/s) * (n+1:ℕ)⌋₊

def orient (b : Bool) (R : ℝ) := if b then R else -R

def side (u : ℝ) := decide (0 ≤ u)

theorem orient_abs (b : Bool) (R : ℝ) (h : 0 ≤ R) : |orient b R| = R := by
  cases b <;> simp [orient,abs_of_nonneg h]

theorem node_mono (l : ℝ) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) : Monotone (node l s n) := by
  intro i j h
  unfold node
  gcongr

theorem node_abs (s : ℝ) (n k : ℕ) :
    |node 0 s n k| = node 0 |s| n k := by
  simp only [node,zero_add,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/(n+1:ℕ))]

theorem node_le {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) {n k : ℕ}
    (hk : k ≤ last s n u) : node 0 s n k ≤ u := by
  have hh : (k : ℝ) ≤ u/s * (n+1:ℕ) :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  rw [node,zero_add,← le_div_iff₀ hs,div_le_iff₀ (by positivity)]
  exact hh

theorem last_le {s u : ℝ} (hs : 0 < s) (hu : u ≤ s) (n : ℕ) : last s n u ≤ n+1 := by
  have h : u/s * (n+1:ℕ) ≤ (n+1:ℕ) :=
    mul_le_of_le_one_left (by positivity) ((div_le_one hs).mpr hu)
  exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast _)

theorem last_measurable (s : ℝ) (n : ℕ) : Measurable (last s n) :=
  ((measurable_id.div_const s).mul_const _).nat_floor

theorem side_measurable : Measurable side := by
  have he : side = (fun u : ℝ => if 0 ≤ u then true else false) := by
    funext u
    by_cases h : 0 ≤ u <;> simp [side,h]
  rw [he]
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem last_tendsto {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (l t : ℝ) :
    Tendsto (fun n => node l t n (last s n u)) atTop (𝓝 (l + (u/s) * t)) := by
  have hn : Tendsto (fun n : ℕ => ((n+1:ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.add
    (((tendsto_nat_floor_mul_div_atTop (div_nonneg hu hs.le)).comp hn).mul_const t)

theorem signed_tendsto {R : ℝ} (hr : 0 < R) (u : ℝ) :
    Tendsto (fun n => node 0 (orient (side u) R) n (last R n |u|)) atTop (𝓝 u) := by
  have hh := last_tendsto hr (abs_nonneg u) 0 (orient (side u) R)
  have he : 0 + |u| / R * orient (side u) R = u := by
    by_cases h : 0 ≤ u
    · simp [side,orient,h,abs_of_nonneg h,div_mul_cancel₀ _ hr.ne']
    · simp [side,orient,h,abs_of_neg (not_le.mp h),div_mul_cancel₀ _ hr.ne']
  rwa [he] at hh

theorem weight_sum (l s : ℝ) (n : ℕ) :
    (∑ k : Index n, (grid l s n k.val).weight) = 1 + |s| := by
  rw [Fin.sum_univ_succ]
  have h (i : Fin (n+1)) : (grid l s n i.succ.val).weight = (1:ℝ) / (n+1:ℕ) * |s| := by
    simp only [grid,Edge.weight,Fin.val_succ,Nat.succ_ne_zero,ne_eq,not_false_eq_true,
      decide_true,if_true,Nat.add_sub_cancel,node]
    rw [show l + (↑(i.val+1):ℝ) / (n+1:ℕ) * s - (l + (i.val:ℝ)/(n+1:ℕ)*s) =
      (1:ℝ)/(n+1:ℕ) * s by push_cast; ring,abs_mul,abs_of_nonneg (by positivity)]
  simp_rw [h]
  rw [show (grid l s n (0 : Index n).val).weight = 1 by simp [grid,Edge.weight],
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    mul_one_div_cancel (by positivity),one_mul]

private theorem telescope_range (l s : ℝ) (n : ℕ) (f : ℝ → ℂ) (m : ℕ) :
    (∑ k ∈ Finset.range (m+1), (grid l s n k).act f) = f (node l s n m) := by
  induction m with
  | zero => simp [grid,Edge.act]
  | succ m ih => rw [Finset.sum_range_succ,ih]; simp [grid,Edge.act]

theorem telescope (l s : ℝ) (n : ℕ) (f : ℝ → ℂ) {m : ℕ} (hm : m ≤ n+1) :
    (∑ k : Index n, if k.val ≤ m then (grid l s n k.val).act f else 0) =
      f (node l s n m) := by
  let g := fun k : ℕ => if k ≤ m then (grid l s n k).act f else 0
  rw [Fin.sum_univ_eq_sum_range g]
  have he : (∑ k ∈ Finset.range (m+1), g k) = ∑ k ∈ Finset.range (n+2), g k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k _ h
    simp [g,show ¬ k ≤ m by rw [Finset.mem_range] at h; omega]
  rw [← he,← telescope_range l s n f m]
  exact Finset.sum_congr rfl fun k hk =>
    if_pos (by rw [Finset.mem_range] at hk; omega)

end Curvature.Initial.Rectangular
