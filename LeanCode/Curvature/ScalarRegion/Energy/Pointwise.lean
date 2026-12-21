import Curvature.ScalarRegion.Energy.Quantities
import Curvature.ScalarRegion.Energy.Current

/-!
# Pointwise bounds for the scalar bulk terms

Lemma 124.7 (`st:fm187-1:cut-energy`). The acceleration is paired
with the three directional scalar products as a single vector. In
the second-form term each column contraction stays intact.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.Frame
open Bel Energy

variable {R : CutData} (F : Frame R) {K : Type*} [Fintype K] (Z : Field R K)
    {p : ChartPoint}

theorem time_le (p : ChartPoint) :
    ∑ m, Z.d m p (R.T p) ^ 2 ≤ F.partialSq Z p :=
  Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (by positivity)

theorem space_le (p : ChartPoint) (j : Spatial) :
    ∑ m, Z.d m p (F.e p j.succ) ^ 2 ≤ F.partialSq Z p := by
  refine Finset.sum_le_sum fun m _ => le_add_of_nonneg_of_le (sq_nonneg _) ?_
  exact Finset.single_le_sum (f := fun i : Spatial => Z.d m p (F.e p i.succ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem acc_bound (p : ChartPoint) :
    |∑ i : Spatial, F.a p i * ∑ m, Z.d m p (F.e p i.succ) * Z.d m p (R.T p)| ≤
      Real.sqrt (F.accSq p) * F.partialSq Z p := by
  let d (m : K) (i : Spatial) := Z.d m p (F.e p i.succ)
  let v (m : K) := Z.d m p (R.T p)
  let x (i : Spatial) := ∑ m, d m i * v m
  have hs : (∑ i, ∑ m, d m i ^ 2) ≤ F.partialSq Z p := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (sq_nonneg _)
  have he : 0 ≤ F.partialSq Z p := by unfold partialSq; positivity
  have hx : ∑ i, x i ^ 2 ≤ (F.partialSq Z p)^2 := by
    calc
      _ ≤ ∑ i, (∑ m, d m i ^ 2) * ∑ m, v m ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by
        rw [← Finset.sum_mul,sq]
        exact mul_le_mul hs (F.time_le Z p) (by positivity) he
  refine (dot_bound (F.a p) x).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq he)

theorem value_pointwise (hp : p ∈ R.Ω) :
    |R.div (R.current (Z.P .value)) p| ≤
      2 * (Real.sqrt (Z.valueSq p) * Real.sqrt (F.partialSq Z p)) := by
  rw [F.div_value Z hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left
    ((dot_bound (fun m => Z.z m p) (fun m => Z.d m p (R.T p))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (F.time_le Z p)) (Real.sqrt_nonneg _)))
    (by norm_num)

theorem energy_pointwise (hp : p ∈ R.Ω) :
    |R.div (R.current (Z.P .energy)) p| ≤
      Real.sqrt (F.sourceSq Z p) * Real.sqrt (F.partialSq Z p) +
      (∑ j, Real.sqrt (F.contractionSq Z j p) * Real.sqrt (F.partialSq Z p)) +
      Real.sqrt (F.accSq p) * F.partialSq Z p := by
  rw [F.div_energy Z hp]
  refine (abs_add_le _ _).trans (add_le_add ?_ (F.acc_bound Z p))
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    exact (dot_bound (fun m => F.source (Z.z m) p) (fun m => Z.d m p (R.T p))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (F.time_le Z p)) (Real.sqrt_nonneg _))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (dot_bound (fun m => ∑ i : Spatial, F.k p i j * Z.d m p (F.e p i.succ))
      (fun m => Z.d m p (F.e p j.succ))).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (F.space_le Z p j)) (Real.sqrt_nonneg _))

end Curvature.ScalarRegion.Frame
